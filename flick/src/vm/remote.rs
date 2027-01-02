//! The remote content store `FLICK_STORE_REMOTE_POLICY` opts into: an HTTP
//! server that mirrors a store's `cas/v1/objects` under a namespace. Objects
//! the local store lacks are read from it; puts reach it only for the kinds
//! the policy lists. Without a policy, or with `--offline`, nothing is sent.
//! Its answers are untrusted: [`LayeredHost`] checks each object before
//! keeping it, and stops asking a server that cannot be reached.

use std::env;
use std::fs::File;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

use flick_core::ir::identity::{ContentId, ContentStore, DirectoryHost, LayeredHost};
use serde::Deserialize;
use tracing::debug;

use crate::package_cache::{HttpHost, plain_endpoint, remote_agent};

const POLICY: &str = "FLICK_STORE_REMOTE_POLICY";

/// The size past which a file is no policy.
const POLICY_LIMIT: u64 = 8192;

static REMOTE: OnceLock<Remote> = OnceLock::new();

/// The operator's file: where the objects are, and what may be sent.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Policy {
    endpoint: String,
    namespace: String,
    #[serde(default)]
    upload: Vec<String>,
    /// The variable that holds a bearer token, which the file never does.
    token_env: Option<String>,
}

struct Remote {
    host: HttpHost,
    upload: Vec<String>,
}

/// Reads the policy once for the whole run, unless the run is offline.
pub(crate) fn configure(offline: bool) {
    let Some(path) = env::var_os(POLICY).filter(|_| !offline) else {
        return;
    };
    match configured(&PathBuf::from(path)) {
        Ok(remote) => {
            let _ = REMOTE.set(remote);
        }
        Err(why) => debug!(remote = %format_args!("{POLICY} is ignored: {why}")),
    }
}

fn configured(path: &Path) -> Result<Remote, String> {
    if !path.is_absolute() {
        return Err("not an absolute path".to_owned());
    }
    let mut bytes = Vec::new();
    (File::open(path).and_then(|file| file.take(POLICY_LIMIT + 1).read_to_end(&mut bytes)))
        .map_err(|error| error.to_string())?;
    if bytes.len() as u64 > POLICY_LIMIT {
        return Err(format!("larger than {POLICY_LIMIT} bytes"));
    }
    let policy: Policy = serde_json::from_slice(&bytes).map_err(|error| error.to_string())?;
    let namespace = &policy.namespace;
    if matches!(namespace.as_str(), "" | "." | "..")
        || !(namespace.bytes()).all(|b| b.is_ascii_alphanumeric() || b"-_.".contains(&b))
    {
        return Err(format!("`{namespace}` is no namespace"));
    }
    if let Some(kind) = (policy.upload.iter()).find(|kind| !ContentId::is_kind(kind)) {
        return Err(format!("`{kind}` is no kind of object"));
    }
    let token = match &policy.token_env {
        None => None,
        Some(name) => Some(
            env::var(name)
                .ok()
                .filter(|token| !token.is_empty() && token.bytes().all(|b| b.is_ascii_graphic()))
                .ok_or_else(|| format!("`{name}` holds no token"))?,
        ),
    };
    let agent = remote_agent();
    if !plain_endpoint(&agent, &policy.endpoint) {
        return Err("the endpoint is no HTTPS address".to_owned());
    }
    let base = format!("{}/{namespace}", policy.endpoint.trim_end_matches('/'));
    Ok(Remote {
        host: HttpHost::new(base, token, agent),
        upload: policy.upload,
    })
}

/// The store at `dir`, in front of the remote the policy names, if any.
pub(super) fn store(dir: &Path) -> ContentStore<LayeredHost<DirectoryHost, HttpHost>> {
    let (host, upload) = REMOTE.get().map_or((None, Vec::new()), |remote| {
        (Some(remote.host.clone()), remote.upload.clone())
    });
    ContentStore::new(LayeredHost::new(
        DirectoryHost::new(dir).leased(),
        host,
        upload,
    ))
}
