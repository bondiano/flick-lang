//! The answers of a backend that emits in units, kept from one build of a
//! project to the next.
//!
//! They lie in the content store in a few packs, so that a build reads some
//! large objects rather than thousands of small ones and an edit writes only
//! the pack of its module. An action names the packs of the project's last
//! build; what an answer depends on is in its own key.

use std::collections::{BTreeMap, HashMap};
use std::fs;
use std::path::Path;
use std::sync::{Mutex, PoisonError};

use flick_backend::{BackendPin, TargetRequest, UnitStore};
use flick_core::ir::identity::{
    ActionHit, ActionKey, ArtifactHash, ContentId, ContentStore, DirectoryHost, VerifiedObject,
};
use flick_core::project::cache::Key;
use flick_core::project::lock::LockedBackend;
use flick_core::project::store::store_dir;

const PROVIDER: &str = "flick/emission-units/v1";
const PACKS: usize = 16;
/// The digits of a key.
const KEY: usize = 64;
// shortcut: a pack past this is not kept, so a project with more than some
// 200 MB of emitted code emits it all again; more packs once one has that
const PACK_LIMIT: usize = 15 << 20;

type Pack = HashMap<String, Vec<u8>>;

pub(super) struct Packs {
    store: Option<(ContentStore<DirectoryHost>, ActionKey)>,
    /// The project, in every pack: no other project has the same object, so
    /// the one a build replaces can go.
    root: Vec<u8>,
    earlier: Option<ActionHit>,
    loaded: Vec<Pack>,
    kept: Vec<Mutex<BTreeMap<String, Vec<u8>>>>,
}

impl Packs {
    /// What the last build of `target` in `root` kept.
    pub(super) fn open(root: &Path, pin: &BackendPin, target: &TargetRequest) -> Self {
        let root = root.to_string_lossy().as_bytes().to_vec();
        let store = store_dir().map(|dir| {
            let host = DirectoryHost::new(&dir);
            // without a directory the store keeps nothing, and the build goes on
            let _ = host.create();
            let store = ContentStore::new(host.leased());
            (store, action(&root, pin, target))
        });
        let earlier = (store.as_ref()).and_then(|(store, key)| store.resolve_action(*key).ok());
        let loaded = (0..PACKS).map(|at| {
            let object = earlier.as_ref()?.outputs.get(&name(at))?;
            decode(&object.payload()?, &root)
        });
        Self {
            loaded: loaded.map(Option::unwrap_or_default).collect(),
            kept: (0..PACKS).map(|_| Mutex::default()).collect(),
            store,
            root,
            earlier,
        }
    }

    /// Keeps the answers of this build for the next. A failure costs the next
    /// build the work of this one.
    pub(super) fn save(self) {
        let Some((store, action)) = self.store else {
            return;
        };
        let mut outputs = BTreeMap::new();
        let mut changed = false;
        for (at, kept) in self.kept.into_iter().enumerate() {
            let kept = kept.into_inner().unwrap_or_else(PoisonError::into_inner);
            let loaded = &self.loaded[at];
            let earlier = self.earlier.as_ref().and_then(|e| e.outputs.get(&name(at)));
            if let Some(object) = earlier
                && kept.len() == loaded.len()
                // an emission that read another offer has a new answer for its key
                && kept.iter().all(|(key, answer)| loaded.get(key) == Some(answer))
            {
                outputs.insert(name(at), object.clone());
                continue;
            }
            changed = true;
            let bytes = encode(&kept, &self.root);
            let id = ContentId::from(ArtifactHash::from_payload(&bytes));
            if bytes.len() <= PACK_LIMIT
                && let Ok(object) = VerifiedObject::from_payload(id, &bytes)
            {
                outputs.insert(name(at), object);
            }
        }
        if !changed || store.publish_action(action, &outputs).is_err() {
            return;
        }
        let Some(earlier) = self.earlier else {
            return;
        };
        let replaced = (earlier.outputs.iter())
            .filter(|(name, old)| outputs.get(*name).is_none_or(|new| new.id() != old.id()))
            .map(|(_, old)| old.id())
            .chain([ContentId::from(earlier.manifest)]);
        remove(store, replaced);
    }
}

/// Removes objects only this project named, unless someone uses the store:
/// then they stay until a collection.
fn remove(store: ContentStore<DirectoryHost>, objects: impl Iterator<Item = ContentId>) {
    let paths: Vec<_> = objects.map(|id| store.host().path(id)).collect();
    // this build's own lease ends first
    drop(store);
    let Some(host) = store_dir().map(|dir| DirectoryHost::new(&dir)) else {
        return;
    };
    if let Ok(Some(_alone)) = host.alone() {
        for path in paths {
            let _ = fs::remove_file(path);
        }
    }
}

impl UnitStore for Packs {
    fn load(&self, module: &str, key: &str) -> Option<Vec<u8>> {
        self.loaded[pack(module)].get(key).cloned()
    }

    fn keep(&self, module: &str, key: &str, answer: Vec<u8>) {
        (self.kept[pack(module)].lock())
            .unwrap_or_else(PoisonError::into_inner)
            .insert(key.to_owned(), answer);
    }
}

/// The builds that keep their answers together: their targets agree. The
/// capabilities a program needs change with an edit and say nothing more.
fn action(root: &[u8], pin: &BackendPin, target: &TargetRequest) -> ActionKey {
    let mut key = Key::default();
    key.add("project", root);
    let target = TargetRequest {
        required_capabilities: Vec::new(),
        ..target.clone()
    };
    key.add("target", format!("{target:?}"));
    let backend = LockedBackend {
        id: pin.identity.id.clone(),
        version: pin.identity.version.clone(),
        sha256: pin.sha256.clone(),
        url: String::new(),
    };
    key.backend_action_key(PROVIDER, &backend)
}

fn name(at: usize) -> String {
    format!("{at:02}")
}

/// The pack of a module, whose answers change together.
fn pack(module: &str) -> usize {
    module
        .bytes()
        .fold(0, |sum, b| (sum * 31 + usize::from(b)) % 65_521)
        % PACKS
}

/// The project, then each answer after its key, both with their lengths.
fn encode(answers: &BTreeMap<String, Vec<u8>>, root: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut put = |bytes: &[u8]| {
        out.extend((bytes.len() as u64).to_le_bytes());
        out.extend(bytes);
    };
    put(root);
    for (key, answer) in answers {
        put(key.as_bytes());
        put(answer);
    }
    out
}

fn decode(mut bytes: &[u8], root: &[u8]) -> Option<Pack> {
    let mut take = || {
        let (length, rest) = bytes.split_first_chunk::<8>()?;
        let length = usize::try_from(u64::from_le_bytes(*length)).ok()?;
        let (taken, rest) = rest.split_at_checked(length)?;
        bytes = rest;
        Some((taken, bytes.is_empty()))
    };
    let (project, mut last) = take()?;
    if project != root {
        return None;
    }
    let mut pack = Pack::new();
    while !last {
        let (key, _) = take()?;
        let answer;
        (answer, last) = take()?;
        let key = str::from_utf8(key).ok().filter(|key| key.len() == KEY)?;
        pack.insert(key.to_owned(), answer.to_vec());
    }
    Some(pack)
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use super::{decode, encode};

    #[test]
    fn a_pack_reads_back_for_its_project_alone() {
        let answers = BTreeMap::from([
            ("a".repeat(64), b"one".to_vec()),
            ("b".repeat(64), Vec::new()),
        ]);
        let bytes = encode(&answers, b"/project");
        let read = decode(&bytes, b"/project").expect("a whole pack");
        assert_eq!(read.into_iter().collect::<BTreeMap<_, _>>(), answers);
        assert!(decode(&bytes, b"/other").is_none());
        assert!(decode(&bytes[..bytes.len() - 9], b"/project").is_none());
        let none = encode(&BTreeMap::new(), b"/project");
        assert!(decode(&none, b"/project").is_some_and(|pack| pack.is_empty()));
    }
}
