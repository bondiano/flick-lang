//! Token generation, constant-time verification, owner-only permissions, and Unix peer-UID checks.

use std::env;
use std::fmt::{self, Write as _};
use std::fs::{self, OpenOptions};
use std::io::{self, Write as _};
use std::path::{Path, PathBuf};
use std::process;
use std::sync::atomic::{AtomicU64, Ordering};

#[cfg(unix)]
use std::os::unix::fs::{FileTypeExt as _, OpenOptionsExt as _, PermissionsExt as _};
#[cfg(unix)]
use std::os::unix::net::UnixListener;
#[cfg(any(target_os = "linux", target_os = "android"))]
use std::os::unix::net::UnixStream;

#[cfg(unix)]
use rustix::fs::Mode;
#[cfg(any(target_os = "linux", target_os = "android"))]
use rustix::net::sockopt::socket_peercred;
#[cfg(unix)]
use rustix::process::{geteuid, umask};

static ENDPOINT_COUNTER: AtomicU64 = AtomicU64::new(1);

/// Secret 256-bit hex token used to authenticate TCP attach sessions.
#[derive(Clone)]
pub(super) struct AuthToken(String);

impl fmt::Debug for AuthToken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("AuthToken([REDACTED])")
    }
}

impl AuthToken {
    /// Generates a 256-bit token from OS cryptographic entropy.
    pub(super) fn generate() -> io::Result<Self> {
        Ok(Self::from_bytes(read_os_random_32()?))
    }

    fn from_bytes(bytes: [u8; 32]) -> Self {
        let mut hex = String::with_capacity(64);
        for b in bytes {
            let _ = write!(hex, "{b:02x}");
        }
        Self(hex)
    }

    // Distinct fixtures for concurrent loopback protocol tests only. Never
    // substitute test data when the production entropy source fails.
    #[cfg(all(test, not(unix)))]
    pub(super) fn loopback_fixture() -> Self {
        use std::hash::{BuildHasher as _, RandomState};
        let state = RandomState::new();
        let mut bytes = [0; 32];
        for (index, word) in bytes.chunks_exact_mut(8).enumerate() {
            word.copy_from_slice(&state.hash_one(index).to_le_bytes());
        }
        Self::from_bytes(bytes)
    }

    /// Verifies `candidate` in constant time without early exit on byte mismatches.
    #[must_use]
    pub(super) fn verify(&self, candidate: &str) -> bool {
        constant_time_eq(self.0.as_bytes(), candidate.trim().as_bytes())
    }

    pub(super) fn write_owner_only(&self, path: &Path) -> io::Result<()> {
        if let Some(parent) = path.parent()
            && !parent.as_os_str().is_empty()
        {
            ensure_private_dir(parent)?;
        }
        let _ = fs::remove_file(path);
        #[cfg(unix)]
        {
            let mut opts = OpenOptions::new();
            opts.write(true).create_new(true).mode(0o600);
            let mut file = opts.open(path)?;
            file.set_permissions(fs::Permissions::from_mode(0o600))?;
            file.write_all(self.0.as_bytes())?;
            file.write_all(b"\n")?;
            file.sync_all()?;
        }
        #[cfg(not(unix))]
        {
            let mut file = OpenOptions::new().write(true).create_new(true).open(path)?;
            file.write_all(self.0.as_bytes())?;
            file.write_all(b"\n")?;
            file.sync_all()?;
        }
        Ok(())
    }
}

#[cfg(unix)]
fn read_os_random_32() -> io::Result<[u8; 32]> {
    use std::io::Read as _;
    let mut file = fs::File::open("/dev/urandom")?;
    let mut buf = [0_u8; 32];
    file.read_exact(&mut buf)?;
    if buf.iter().all(|&b| b == 0) {
        return Err(io::Error::other("OS CSPRNG returned all-zero bytes"));
    }
    Ok(buf)
}

#[cfg(not(unix))]
fn read_os_random_32() -> io::Result<[u8; 32]> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        "OS CSPRNG unavailable on this target",
    ))
}

#[must_use]
pub(super) fn constant_time_eq(expected: &[u8], provided: &[u8]) -> bool {
    let mut diff = expected.len() ^ provided.len();
    let max_len = expected.len().max(provided.len());
    for idx in 0..max_len {
        let a = expected.get(idx).copied().unwrap_or(0);
        let b = provided.get(idx).copied().unwrap_or(0);
        diff |= usize::from(a ^ b);
    }
    diff == 0
}

/// Returns an owner-only runtime directory (`0700` on Unix) for auto socket/token files.
///
/// # Errors
///
/// Returns an [`io::Error`] if the runtime directory cannot be created or secured.
pub fn default_attach_runtime_dir() -> io::Result<PathBuf> {
    #[cfg(unix)]
    let uid_suffix = current_euid().to_string();
    #[cfg(not(unix))]
    let uid_suffix = "user".to_owned();
    let base = if let Some(xdg) = env::var_os("XDG_RUNTIME_DIR")
        .map(PathBuf::from)
        .filter(|p| !p.as_os_str().is_empty() && p.as_os_str().len() <= 72)
    {
        xdg.join("flick")
    } else {
        env::temp_dir().join(format!("flick-runtime-{uid_suffix}"))
    };
    ensure_private_dir(&base)?;
    Ok(base)
}

#[cfg(unix)]
pub(super) fn allocate_auto_unix_path() -> io::Result<PathBuf> {
    let dir = default_attach_runtime_dir()?;
    let seq = ENDPOINT_COUNTER.fetch_add(1, Ordering::Relaxed);
    Ok(dir.join(format!("attach-{}-{seq}.sock", process::id())))
}

pub(super) fn allocate_auto_token_path() -> io::Result<PathBuf> {
    let dir = default_attach_runtime_dir()?;
    let seq = ENDPOINT_COUNTER.fetch_add(1, Ordering::Relaxed);
    Ok(dir.join(format!("attach-{}-{seq}.token", process::id())))
}

pub(super) fn ensure_private_dir(dir: &Path) -> io::Result<()> {
    if !dir.exists() {
        fs::create_dir_all(dir)?;
    }
    #[cfg(unix)]
    {
        fs::set_permissions(dir, fs::Permissions::from_mode(0o700))?;
    }
    Ok(())
}

/// Binds a Unix domain socket at `path` with owner-only `0600` permissions.
#[cfg(unix)]
pub(super) fn bind_owner_only_unix(path: &Path) -> io::Result<UnixListener> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
        && !parent.exists()
    {
        ensure_private_dir(parent)?;
    }
    if path.exists() {
        let meta = fs::symlink_metadata(path)?;
        if meta.file_type().is_symlink() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "refusing to bind Unix socket over a symlink",
            ));
        }
        // Only remove a stale socket file, never a regular file.
        if meta.file_type().is_socket() {
            let _ = fs::remove_file(path);
        } else {
            return Err(io::Error::new(
                io::ErrorKind::AlreadyExists,
                format!(
                    "path `{}` already exists and is not a socket",
                    path.display()
                ),
            ));
        }
    }
    // Temporarily tighten process umask to 0o177 while binding so the socket
    // inode is created with 0o600 permissions before `chmod` even runs.
    let prev_umask = umask(Mode::from_raw_mode(0o177));
    let bind_res = UnixListener::bind(path);
    let _ = umask(prev_umask);
    let listener = bind_res?;
    fs::set_permissions(path, fs::Permissions::from_mode(0o600))?;
    Ok(listener)
}

#[cfg(unix)]
#[must_use]
pub(super) fn current_euid() -> u32 {
    geteuid().as_raw()
}

/// Verifies that the peer of `stream` has effective UID `expected_uid`.
#[cfg(any(target_os = "linux", target_os = "android"))]
pub(super) fn verify_unix_peer_uid(stream: &UnixStream, expected_uid: u32) -> Result<(), String> {
    let cred =
        socket_peercred(stream).map_err(|err| format!("failed to read peer credentials: {err}"))?;
    let peer_uid = cred.uid.as_raw();
    if peer_uid != expected_uid {
        return Err(format!("unauthorized unix peer uid {peer_uid}"));
    }
    Ok(())
}

/// Removes ephemeral socket and token files when [`super::AttachServer`] shuts down.
pub(super) struct CleanupGuard {
    paths: Vec<PathBuf>,
}

impl CleanupGuard {
    pub(super) fn new(paths: Vec<PathBuf>) -> Self {
        Self { paths }
    }
}

impl Drop for CleanupGuard {
    fn drop(&mut self) {
        for path in &self.paths {
            let _ = fs::remove_file(path);
        }
    }
}
