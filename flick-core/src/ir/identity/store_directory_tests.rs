use std::cell::Cell;
use std::env;
use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::process::{self, Command};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, SystemTime};

use super::store_conformance::{conformance, type_frame, type_id, type_object, wire};
use super::{
    ActionKey, AddressError, ArtifactHash, ContentId, ContentStore, DirectoryHost, FrameError,
    InterfaceHash, MemoryHost, Mismatch, QueryKey, SpecializationKey, StoreError, StoreHost,
    Trimmed, VerifiedObject,
};

mod quarantine;

/// A directory removed when the test ends.
struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let n = NEXT.fetch_add(1, Ordering::Relaxed);
        let path = env::temp_dir().join(format!("flick-store-{label}-{}-{n}", process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("a temporary directory");
        Self(path)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Every file under `dir` whose name starts with the staging prefix.
fn staged(dir: &Path) -> Vec<PathBuf> {
    let mut found = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(dir) = stack.pop() {
        for entry in fs::read_dir(&dir).into_iter().flatten().flatten() {
            let path = entry.path();
            if path.is_dir() {
                stack.push(path);
            } else if entry.file_name().to_string_lossy().starts_with(".staging-") {
                found.push(path);
            }
        }
    }
    found
}

#[test]
fn a_directory_host_meets_the_conformance_cases() {
    let root = TempDir::new("conformance");
    let next = Cell::new(0);
    conformance(|| {
        next.set(next.get() + 1);
        DirectoryHost::new(&root.0.join(next.get().to_string()))
    });
    assert!(staged(&root.0).is_empty(), "every put published its file");
}

#[test]
fn objects_are_files_named_by_their_whole_address() {
    let root = Path::new("store-root");
    let host = DirectoryHost::new(root);
    let object = type_object(b"named");
    let path = host.path(object.id());
    let relative = path.strip_prefix(root).expect("under the root");
    let parts: Vec<_> = relative.iter().map(|part| part.to_string_lossy()).collect();
    let name = &parts[4];
    assert_eq!(
        (&*parts[0], &*parts[1], &*parts[2]),
        ("cas", "v1", "objects")
    );
    assert_eq!(parts.len(), 5);
    assert_eq!(name.len(), 72);
    assert!(
        name.bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
    );
    assert_eq!(
        &name[..8],
        "01010201",
        "protocol, algorithm, domain and schema"
    );
    assert_eq!(parts[3], name[8..10], "sharded by the first digest byte");
    // the same digest under another domain is another object
    let interface: ContentId = InterfaceHash::from_wire(&wire(InterfaceHash::DOMAIN_TAG, b"x"))
        .expect("an address")
        .into();
    let typed = type_id(b"x");
    assert_ne!(host.path(interface), host.path(typed));
}

#[test]
fn malformed_addresses_are_refused_before_they_name_a_path() {
    let good = wire(ArtifactHash::DOMAIN_TAG, b"artifact");
    let id = ContentId::from_wire(&good).expect("an artifact address");
    assert_eq!(
        DirectoryHost::new(Path::new("r")).path(id).iter().count(),
        6
    );
    let with = |at: usize, byte: u8| {
        let mut wire = good;
        wire[at] = byte;
        ContentId::from_wire(&wire)
    };
    assert_eq!(
        ContentId::from_wire(&good[..35]),
        Err(AddressError::Length(35))
    );
    assert_eq!(
        ContentId::from_wire(&[good.as_slice(), &[0]].concat()),
        Err(AddressError::Length(37))
    );
    assert_eq!(with(0, 2), Err(AddressError::Protocol(2)));
    assert_eq!(with(1, 2), Err(AddressError::Algorithm(2)));
    for domain in [0, 16, 255] {
        assert_eq!(with(2, domain), Err(AddressError::UnknownDomain(domain)));
    }
    assert_eq!(with(3, 2), Err(AddressError::Schema(2)));
    // computations are named by keys, which address no content
    for key in [
        SpecializationKey::DOMAIN_TAG,
        QueryKey::DOMAIN_TAG,
        ActionKey::DOMAIN_TAG,
    ] {
        assert_eq!(with(2, key), Err(AddressError::UnknownDomain(key)));
    }
}

#[test]
fn an_unsupported_schema_and_a_missing_object_leave_the_others_readable() {
    let root = TempDir::new("isolation");
    let store = ContentStore::new(DirectoryHost::new(&root.0));
    let kept: Vec<_> = [b"first".as_slice(), b"second", b"third"]
        .into_iter()
        .map(type_object)
        .collect();
    for object in &kept {
        store.put(object).expect("a put");
    }
    let version = type_frame(2, b"from a later compiler");
    let versioned = type_id(&version);
    store.host().write(versioned, &version).expect("a write");
    fs::remove_file(store.host().path(kept[1].id())).expect("an object file");
    assert!(matches!(
        store.get(versioned),
        Err(StoreError::Corrupt(Mismatch::Frame(
            FrameError::UnknownSchema { found: 2, .. }
        )))
    ));
    assert!(matches!(store.get(kept[1].id()), Ok(None)));
    for object in [&kept[0], &kept[2]] {
        assert_eq!(store.get(object.id()).ok().flatten().as_ref(), Some(object));
    }
}

/// The objects of the restart test: each process builds them alike.
fn restart_objects(set: &str) -> Vec<VerifiedObject> {
    [16, 4 << 10, 1 << 20]
        .into_iter()
        .map(|len| {
            let payload: Vec<u8> = format!("{set}:{len}:").bytes().cycle().take(len).collect();
            VerifiedObject::from_payload(ArtifactHash::from_payload(&payload).into(), &payload)
                .expect("an artifact")
        })
        .chain([type_object(set.as_bytes())])
        .collect()
}

/// What the in-memory adapter answers for `objects`.
fn in_memory(objects: &[VerifiedObject]) -> Vec<(ContentId, Vec<u8>)> {
    let store = ContentStore::new(MemoryHost::default());
    objects
        .iter()
        .map(|object| {
            let id = store.put(object).expect("a put");
            (
                id,
                store
                    .get(id)
                    .expect("a read")
                    .expect("kept")
                    .bytes()
                    .to_vec(),
            )
        })
        .collect()
}

/// `objects` as `root` answers them.
fn on_disk(root: &Path, objects: &[VerifiedObject]) -> Vec<(ContentId, Vec<u8>)> {
    let store = ContentStore::new(DirectoryHost::new(root));
    objects
        .iter()
        .map(|object| {
            let read = store.get(object.id()).expect("a read").expect("kept");
            (read.id(), read.bytes().to_vec())
        })
        .collect()
}

const RESTART_ROOT: &str = "FLICK_STORE_RESTART_ROOT";

/// One process writes, another reads after it exits, and the reverse; both
/// answer what the in-memory adapter answers.
#[test]
fn objects_survive_a_restart_into_another_process() {
    if let Some(root) = env::var_os(RESTART_ROOT) {
        let root = PathBuf::from(root);
        let first = restart_objects("first");
        assert!(
            on_disk(&root, &first) == in_memory(&first),
            "the first objects"
        );
        let store = ContentStore::new(DirectoryHost::new(&root));
        for object in restart_objects("second") {
            store.put(&object).expect("a put");
        }
        return;
    }
    let root = TempDir::new("restart");
    let first = restart_objects("first");
    let store = ContentStore::new(DirectoryHost::new(&root.0));
    for object in &first {
        store.put(object).expect("a put");
    }
    drop(store);
    let current = thread::current();
    let reader = Command::new(env::current_exe().expect("the test program"))
        .args([
            "--exact",
            current.name().expect("the test name"),
            "--nocapture",
        ])
        .env(RESTART_ROOT, &root.0)
        .output()
        .expect("another process");
    assert!(
        reader.status.success() && String::from_utf8_lossy(&reader.stdout).contains("1 passed"),
        "{reader:?}"
    );
    let second = restart_objects("second");
    assert!(
        on_disk(&root.0, &second) == in_memory(&second),
        "the second objects"
    );
    assert!(
        on_disk(&root.0, &first) == in_memory(&first),
        "the first objects"
    );
}

#[test]
fn writers_of_the_same_objects_race_without_harm() {
    let root = TempDir::new("race");
    let objects: Vec<_> = (0..64u8).map(|n| type_object(&[n; 40])).collect();
    thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                let store = ContentStore::new(DirectoryHost::new(&root.0));
                for object in &objects {
                    store.put(object).expect("a put");
                }
            });
        }
    });
    assert_eq!(on_disk(&root.0, &objects), in_memory(&objects));
    assert!(staged(&root.0).is_empty());
}

/// A root the process may not write keeps serving its objects, and a put
/// fails, so the caller computes without the store.
#[cfg(unix)]
#[test]
fn a_root_without_write_permission_serves_reads_and_refuses_puts() {
    use std::os::unix::fs::PermissionsExt;

    let root = TempDir::new("read-only");
    let store = ContentStore::new(DirectoryHost::new(&root.0));
    let kept = type_object(b"kept");
    store.put(&kept).expect("a put");
    let shard = store
        .host()
        .path(kept.id())
        .parent()
        .expect("a shard")
        .to_path_buf();
    let locked = |mode| {
        for dir in shard.ancestors().take_while(|dir| dir.starts_with(&root.0)) {
            fs::set_permissions(dir, fs::Permissions::from_mode(mode)).expect("permissions");
        }
    };
    locked(0o555);
    // a superuser writes anyway; the refusal is then not observable
    let probe = fs::write(shard.join("probe"), b"");
    if probe.is_ok() {
        locked(0o755);
        return;
    }
    assert_eq!(store.get(kept.id()).ok().flatten(), Some(kept.clone()));
    assert!(store.put(&type_object(b"kept")).is_ok(), "already kept");
    // in the locked shard or in a new one the objects directory refuses
    for refused in [type_object(b"fresh"), type_object(b"another")] {
        assert!(matches!(store.put(&refused), Err(StoreError::Io(_))));
        assert!(matches!(store.get(refused.id()), Ok(None)));
    }
    locked(0o755);
}

/// The names in `dir`, sorted.
fn names(dir: &Path) -> Vec<String> {
    let mut names: Vec<_> = fs::read_dir(dir)
        .expect("a directory")
        .map(|entry| {
            entry
                .expect("an entry")
                .file_name()
                .to_string_lossy()
                .into_owned()
        })
        .collect();
    names.sort();
    names
}

/// A sweep removes a staging file only once it is old and its writer no
/// longer holds the lock, and never an object, however old.
#[test]
fn a_sweep_removes_only_the_staging_files_of_killed_writers() {
    let root = TempDir::new("sweep");
    let host = DirectoryHost::new(&root.0);
    host.sweep();
    assert!(!root.0.join("cas").exists(), "a sweep creates nothing");
    let store = ContentStore::new(host);
    let kept = type_object(b"kept");
    store.put(&kept).expect("a put");
    let path = store.host().path(kept.id());
    let shard = path.parent().expect("a shard");
    let long_ago = SystemTime::now() - Duration::from_hours(2);
    let written = |path: &Path, modified| {
        let file = File::options()
            .create(true)
            .truncate(false)
            .write(true)
            .open(path)
            .expect("a file");
        file.set_modified(modified).expect("a time of writing");
        file
    };
    drop(written(&path, long_ago));
    drop(written(&shard.join(".staging-killed"), long_ago));
    drop(written(&shard.join(".staging-fresh"), SystemTime::now()));
    let writer = written(&shard.join(".staging-writing"), long_ago);
    writer.lock().expect("the writer's lock");
    store.host().sweep();
    let object = path.file_name().expect("a name").to_string_lossy();
    assert_eq!(
        names(shard),
        [".staging-fresh", ".staging-writing", &object]
    );
    drop(writer);
    store.host().sweep();
    assert_eq!(names(shard), [".staging-fresh", &*object]);
    assert_eq!(store.get(kept.id()).ok().flatten(), Some(kept));
}

/// Past its size a store loses the objects written first, and none while a
/// reader holds a lease.
#[test]
fn a_store_past_its_size_loses_the_objects_written_first() {
    let root = TempDir::new("trim");
    let store = ContentStore::new(DirectoryHost::new(&root.0));
    let objects: Vec<_> = (1..=4u8).map(|n| type_object(&[n; 40])).collect();
    let start = SystemTime::now() - Duration::from_hours(1);
    for (n, object) in (0..).zip(&objects) {
        store.put(object).expect("a put");
        File::options()
            .write(true)
            .open(store.host().path(object.id()))
            .and_then(|file| file.set_modified(start + Duration::from_secs(n)))
            .expect("a time of writing");
    }
    let size = fs::metadata(store.host().path(objects[0].id())).map_or(0, |meta| meta.len());
    let kept = || -> Vec<bool> {
        (objects.iter())
            .map(|object| store.host().path(object.id()).exists())
            .collect()
    };
    let reader = DirectoryHost::new(&root.0).leased();
    assert_eq!(store.host().trim(2 * size), None);
    assert_eq!(
        kept(),
        [true; 4],
        "a reader may be on its way to any of them"
    );
    drop(reader);
    let trimmed = |removed| Trimmed {
        removed,
        freed: removed * size,
        kept: (4 - removed) * size,
    };
    assert_eq!(store.host().trim(4 * size), Some(trimmed(0)));
    assert_eq!(kept(), [true; 4], "they fit");
    assert_eq!(store.host().trim(2 * size), Some(trimmed(2)));
    assert_eq!(kept(), [false, false, true, true]);
}
