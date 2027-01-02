//! The answers of a backend that emits in units, kept from one build of a
//! project to the next.
//!
//! They lie in the content store in a few packs, so that a build reads some
//! large objects rather than thousands of small ones and an edit writes only
//! the pack of its module. An action for each pack names its objects of the
//! project's last build; what an answer depends on is in its own key.

use std::collections::{BTreeMap, HashMap};
use std::num::NonZeroU64;
use std::path::Path;
use std::sync::{Arc, Mutex, PoisonError};
use std::{fs, mem, thread};

use flick_backend::{BackendPin, Shared, TargetRequest, UnitStore};
use flick_core::ir::identity::{
    ActionKey, ArtifactHash, ContentId, ContentStore, DirectoryHost, VerifiedObject,
};
use flick_core::project::cache::Key;
use flick_core::project::lock::LockedBackend;
use flick_core::project::store::store_dir;

const PROVIDER: &str = "flick/emission-units/v1";
const PACKS: usize = 16;
/// The digits of a key.
const KEY: usize = 64;
/// The store takes no larger object: a pack that is one lies in several.
// shortcut: a single answer past this is made again by each build; keep it in
// pieces once a program has one
const OBJECT_LIMIT: usize = 15 << 20;

/// The answers of some modules, which change together.
#[derive(Default)]
struct Pack {
    loaded: HashMap<String, Shared>,
    /// The objects with what was loaded, and their manifest.
    earlier: Vec<ContentId>,
    kept: Mutex<BTreeMap<String, Shared>>,
}

pub(super) struct Packs {
    store: Option<ContentStore<DirectoryHost>>,
    actions: Vec<ActionKey>,
    /// The project, in every pack: no other project has the same object, so
    /// the one a build replaces can go.
    root: Vec<u8>,
    /// By the number [`pack`] gives a module.
    answers: Vec<Pack>,
}

/// An object of the store, in the memory it was read to.
struct Object(VerifiedObject);

impl AsRef<[u8]> for Object {
    fn as_ref(&self) -> &[u8] {
        self.0.bytes()
    }
}

impl Packs {
    /// What the last build of `target` in `root` with the limit `fuel` kept.
    pub(super) fn open(
        root: &Path,
        pin: &BackendPin,
        target: &TargetRequest,
        fuel: Option<NonZeroU64>,
    ) -> Self {
        let root = root.to_string_lossy().as_bytes().to_vec();
        let store = store_dir().map(|dir| {
            let host = DirectoryHost::new(&dir);
            // without a directory the store keeps nothing, and the build goes on
            let _ = host.create();
            ContentStore::new(host.leased())
        });
        let actions = actions(&root, pin, target, fuel);
        let answers = match &store {
            Some(store) => thread::scope(|scope| {
                let read = |action| Pack::read(store, action, &root);
                let reads = actions
                    .iter()
                    .map(|&action| scope.spawn(move || read(action)));
                let reads: Vec<_> = reads.collect();
                // one that failed only makes its answers again
                (reads
                    .into_iter()
                    .map(|read| read.join().unwrap_or_default()))
                .collect()
            }),
            None => actions.iter().map(|_| Pack::default()).collect(),
        };
        Self {
            store,
            actions,
            root,
            answers,
        }
    }

    /// Keeps the answers of this build for the next. A failure costs the next
    /// build the work of this one.
    pub(super) fn save(self) {
        let Some(store) = self.store else {
            return;
        };
        let mut replaced = Vec::new();
        for (action, pack) in self.actions.into_iter().zip(self.answers) {
            replaced.extend(pack.save(&store, action, &self.root));
        }
        remove(store, &replaced);
    }
}

impl Pack {
    fn read(store: &ContentStore<DirectoryHost>, action: ActionKey, root: &[u8]) -> Self {
        let Ok(hit) = store.resolve_action(action) else {
            return Self::default();
        };
        let mut pack = Self::default();
        pack.earlier.push(hit.manifest.into());
        for object in hit.outputs.into_values() {
            pack.earlier.push(object.id());
            let length = object.payload().map_or(0, <[u8]>::len);
            let whole = object.bytes().len();
            let payload = Shared::new(Arc::new(Object(object)), whole - length..whole);
            let answers = payload.and_then(|payload| decode(&payload, root));
            pack.loaded.extend(answers.into_iter().flatten());
        }
        pack
    }

    /// Keeps what the build kept in the place of what was loaded, and gives
    /// the objects that no build needs any more.
    fn save(
        self,
        store: &ContentStore<DirectoryHost>,
        action: ActionKey,
        root: &[u8],
    ) -> Vec<ContentId> {
        let kept = self
            .kept
            .into_inner()
            .unwrap_or_else(PoisonError::into_inner);
        let same = |(key, answer): (&String, &Shared)| {
            self.loaded.get(key).is_some_and(|loaded| loaded.is(answer))
        };
        if kept.len() == self.loaded.len() && kept.iter().all(same) {
            return Vec::new();
        }
        let mut outputs = BTreeMap::new();
        for (at, bytes) in encode(&kept, root, OBJECT_LIMIT).iter().enumerate() {
            let id = ContentId::from(ArtifactHash::from_payload(bytes));
            if let Ok(object) = VerifiedObject::from_payload(id, bytes) {
                outputs.insert(format!("{at:04}"), object);
            }
        }
        let Ok(manifest) = store.publish_action(action, &outputs) else {
            return Vec::new();
        };
        let now = [manifest.into()];
        let now = || (outputs.values().map(VerifiedObject::id)).chain(now);
        let replaced = self.earlier.into_iter();
        replaced
            .filter(|old| now().all(|new| new != *old))
            .collect()
    }
}

/// Removes objects only this project named, unless someone uses the store:
/// then they stay until a collection.
fn remove(store: ContentStore<DirectoryHost>, objects: &[ContentId]) {
    let paths: Vec<_> = (objects.iter()).map(|&id| store.host().path(id)).collect();
    // this build's own lease ends first
    drop(store);
    let Some(host) = store_dir().map(|dir| DirectoryHost::new(&dir)) else {
        return;
    };
    if !paths.is_empty()
        && let Ok(Some(_alone)) = host.alone()
    {
        for path in paths {
            let _ = fs::remove_file(path);
        }
    }
}

impl UnitStore for Packs {
    fn load(&self, module: &str, key: &str) -> Option<Shared> {
        self.answers[pack(module)].loaded.get(key).cloned()
    }

    fn keep(&self, module: &str, key: &str, answer: Shared) {
        (self.answers[pack(module)].kept.lock())
            .unwrap_or_else(PoisonError::into_inner)
            .insert(key.to_owned(), answer);
    }
}

/// The packs of the builds that keep their answers together: their targets
/// agree, and the fuel, since one with less may have to fail. The capabilities
/// a program needs change with an edit and say nothing more.
fn actions(
    root: &[u8],
    pin: &BackendPin,
    target: &TargetRequest,
    fuel: Option<NonZeroU64>,
) -> Vec<ActionKey> {
    let target = TargetRequest {
        required_capabilities: Vec::new(),
        ..target.clone()
    };
    let backend = LockedBackend {
        id: pin.identity.id.clone(),
        version: pin.identity.version.clone(),
        sha256: pin.sha256.clone(),
        url: String::new(),
    };
    let action = |at: usize| {
        let mut key = Key::default();
        key.add("project", root);
        key.add("target", format!("{target:?}"));
        key.add("fuel", format!("{fuel:?}"));
        key.add("pack", at.to_string());
        key.backend_action_key(PROVIDER, &backend)
    };
    (0..PACKS).map(action).collect()
}

/// The pack of a module.
fn pack(module: &str) -> usize {
    module
        .bytes()
        .fold(0, |sum, b| (sum * 31 + usize::from(b)) % 65_521)
        % PACKS
}

/// Objects of at most `limit` bytes with the `answers`: in each the project,
/// then answers after their keys, all with their lengths.
fn encode(answers: &BTreeMap<String, Shared>, root: &[u8], limit: usize) -> Vec<Vec<u8>> {
    let put = |out: &mut Vec<u8>, bytes: &[u8]| {
        out.extend((bytes.len() as u64).to_le_bytes());
        out.extend(bytes);
    };
    let mut head = Vec::new();
    put(&mut head, root);
    let mut objects = Vec::new();
    let mut last = head.clone();
    for (key, answer) in answers {
        let length = 16 + key.len() + answer.len();
        if head.len() + length > limit {
            continue;
        }
        if last.len() + length > limit {
            objects.push(mem::replace(&mut last, head.clone()));
        }
        put(&mut last, key.as_bytes());
        put(&mut last, answer);
    }
    objects.push(last);
    objects
}

fn decode(bytes: &Shared, root: &[u8]) -> Option<Vec<(String, Shared)>> {
    let mut at = 0;
    let mut take = || {
        let start = at + 8;
        let length = bytes.get(at..start)?.first_chunk::<8>()?;
        at = start.checked_add(usize::try_from(u64::from_le_bytes(*length)).ok()?)?;
        Some((bytes.part(start..at)?, at == bytes.len()))
    };
    let (project, mut last) = take()?;
    if *project != *root {
        return None;
    }
    let mut answers = Vec::new();
    while !last {
        let (key, _) = take()?;
        let answer;
        (answer, last) = take()?;
        let key = str::from_utf8(&key).ok().filter(|key| key.len() == KEY)?;
        answers.push((key.to_owned(), answer));
    }
    Some(answers)
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use flick_backend::Shared;

    use super::{decode, encode};

    fn answers(list: &[(&str, &[u8])]) -> BTreeMap<String, Shared> {
        let answer = |(key, answer): &(&str, &[u8])| (key.repeat(64), answer.to_vec().into());
        list.iter().map(answer).collect()
    }

    /// The keys and the bytes of `answers`.
    fn plain(answers: impl IntoIterator<Item = (String, Shared)>) -> BTreeMap<String, Vec<u8>> {
        let plain = |(key, answer): (String, Shared)| (key, answer.to_vec());
        answers.into_iter().map(plain).collect()
    }

    fn read(objects: &[Vec<u8>]) -> BTreeMap<String, Vec<u8>> {
        let read = |object: &Vec<u8>| decode(&object.clone().into(), b"/project");
        plain((objects.iter()).flat_map(|object| read(object).expect("a whole pack")))
    }

    #[test]
    fn a_pack_reads_back_for_its_project_alone() {
        let answers = answers(&[("a", b"one"), ("b", b"")]);
        let objects = encode(&answers, b"/project", 1000);
        assert_eq!(objects.len(), 1);
        assert_eq!(read(&objects), plain(answers));
        let bytes = &objects[0];
        assert!(decode(&bytes.clone().into(), b"/other").is_none());
        let torn = bytes[..bytes.len() - 9].to_vec();
        assert!(decode(&torn.into(), b"/project").is_none());
        let none = encode(&BTreeMap::new(), b"/project", 1000);
        assert!(read(&none).is_empty());
    }

    #[test]
    fn a_large_pack_lies_in_objects_under_the_limit() {
        let all = answers(&[("a", &[1; 90]), ("b", &[2; 90]), ("c", &[3; 90])]);
        let objects = encode(&all, b"/project", 400);
        assert_eq!(objects.iter().map(Vec::len).collect::<Vec<_>>(), [356, 186]);
        assert_eq!(read(&objects), plain(all.clone()));
        // one that no object has room for is left out alone
        let mut larger = all.clone();
        larger.insert("bc".repeat(32), vec![4; 400].into());
        assert_eq!(read(&encode(&larger, b"/project", 400)), plain(all));
    }
}
