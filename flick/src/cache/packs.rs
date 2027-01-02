//! What a build makes in units, kept for the next build of the project: the
//! answers of a backend, or the definitions of a VM image.
//!
//! They lie in the content store in a few packs, so that a build reads some
//! large objects rather than thousands of small ones and an edit writes only
//! the pack of its module. An action names the packs of the project's last
//! build; what an answer depends on is in its own key.

use std::collections::{BTreeMap, HashMap};
use std::fs;
use std::ops::Range;
use std::path::Path;
use std::sync::{Mutex, PoisonError};

#[cfg(feature = "wasm-backends")]
use flick_backend::UnitStore;
use flick_core::ir::identity::{
    ActionHit, ActionKey, ArtifactHash, ContentId, ContentStore, DirectoryHost, VerifiedObject,
};
use flick_core::project::cache::Key;
use flick_core::project::store::store_dir;

const PACKS: usize = 16;
// shortcut: a pack past this is not kept, so a project with more than some
// 200 MB of emitted code emits it all again; more packs once one has that
const PACK_LIMIT: usize = 15 << 20;

/// Where the answer for a key lies in the payload of its pack.
type Pack = HashMap<String, Range<usize>>;

pub struct Packs {
    store: Option<(ContentStore<DirectoryHost>, ActionKey)>,
    /// The project, in every pack: no other project has the same object, so
    /// the one a build replaces can go.
    root: Vec<u8>,
    earlier: Option<ActionHit>,
    loaded: Vec<Pack>,
    /// The answers for the next build; `None` for one that stays as it is.
    kept: Vec<Mutex<BTreeMap<String, Option<Vec<u8>>>>>,
}

impl Packs {
    /// What the last build in `root` kept that `action` also names: it
    /// makes the key of the inputs, to which the project is added.
    pub fn open(root: &Path, mut inputs: Key, action: impl FnOnce(Key) -> ActionKey) -> Self {
        let root = root.to_string_lossy().as_bytes().to_vec();
        inputs.add("project", root.clone());
        let store = store_dir().map(|dir| {
            let host = DirectoryHost::new(&dir);
            // without a directory the store keeps nothing, and the build goes on
            let _ = host.create();
            (ContentStore::new(host.leased()), action(inputs))
        });
        let earlier = (store.as_ref()).and_then(|(store, key)| store.resolve_action(*key).ok());
        let loaded = (0..PACKS).map(|at| {
            let object = earlier.as_ref()?.outputs.get(&name(at))?;
            decode(object.payload()?, &root)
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
    pub fn save(mut self) {
        let Some((store, action)) = self.store.take() else {
            return;
        };
        let mut outputs = BTreeMap::new();
        let mut changed = false;
        for (at, kept) in self.kept.iter().enumerate() {
            let kept = kept.lock().unwrap_or_else(PoisonError::into_inner);
            let earlier = self.earlier.as_ref().and_then(|e| e.outputs.get(&name(at)));
            let loaded = |key: &str| self.loaded_at(at, key);
            // an emission that read another offer has a new answer for its key
            let same = |(key, answer): (&String, &Option<Vec<u8>>)| {
                (answer.as_deref()).is_none_or(|answer| loaded(key) == Some(answer))
            };
            if let Some(object) = earlier
                && kept.len() == self.loaded[at].len()
                && kept.iter().all(same)
            {
                outputs.insert(name(at), object.clone());
                continue;
            }
            changed = true;
            let answers = kept.iter().filter_map(|(key, answer)| {
                let answer = answer.as_deref().or_else(|| loaded(key))?;
                Some((key.as_str(), answer))
            });
            let bytes = encode(answers, &self.root);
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

    fn loaded_at(&self, at: usize, key: &str) -> Option<&[u8]> {
        let range = self.loaded[at].get(key)?.clone();
        let object = self.earlier.as_ref()?.outputs.get(&name(at))?;
        object.payload()?.get(range)
    }

    /// The answer for `key` that an earlier build kept.
    pub fn loaded(&self, module: &str, key: &str) -> Option<&[u8]> {
        self.loaded_at(pack(module), key)
    }

    /// Keeps an answer for the next build: a new one, or that which
    /// [`Self::loaded`] gives.
    pub fn keep_for(&self, module: &str, key: &str, answer: Option<Vec<u8>>) {
        (self.kept[pack(module)].lock())
            .unwrap_or_else(PoisonError::into_inner)
            .insert(key.to_owned(), answer);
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

#[cfg(feature = "wasm-backends")]
impl UnitStore for Packs {
    fn load(&self, module: &str, key: &str) -> Option<Vec<u8>> {
        self.loaded(module, key).map(<[u8]>::to_vec)
    }

    fn keep(&self, module: &str, key: &str, answer: Vec<u8>) {
        self.keep_for(module, key, Some(answer));
    }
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
fn encode<'a>(answers: impl Iterator<Item = (&'a str, &'a [u8])>, root: &[u8]) -> Vec<u8> {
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

fn decode(bytes: &[u8], root: &[u8]) -> Option<Pack> {
    let mut at = 0;
    let project = take(bytes, &mut at)?;
    if bytes[project] != *root {
        return None;
    }
    let mut pack = Pack::new();
    while at < bytes.len() {
        let key = str::from_utf8(&bytes[take(bytes, &mut at)?]).ok()?;
        pack.insert(key.to_owned(), take(bytes, &mut at)?);
    }
    Some(pack)
}

/// The place of the bytes whose length is at `at`, which then is behind them.
fn take(bytes: &[u8], at: &mut usize) -> Option<Range<usize>> {
    let (length, _) = bytes.get(*at..)?.split_first_chunk::<8>()?;
    let start = *at + 8;
    let end = start.checked_add(usize::try_from(u64::from_le_bytes(*length)).ok()?)?;
    *at = end;
    (end <= bytes.len()).then_some(start..end)
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use super::{decode, encode};

    #[test]
    fn a_pack_reads_back_for_its_project_alone() {
        let (one, none) = ("a".repeat(64), "b".repeat(64));
        let answers = [(one.as_str(), &b"one"[..]), (none.as_str(), &[])];
        let bytes = encode(answers.into_iter(), b"/project");
        let read = decode(&bytes, b"/project").expect("a whole pack");
        let read = read
            .iter()
            .map(|(key, at)| (key.as_str(), &bytes[at.clone()]));
        assert_eq!(BTreeMap::from_iter(read), BTreeMap::from(answers));
        assert!(decode(&bytes, b"/other").is_none());
        assert!(decode(&bytes[..bytes.len() - 9], b"/project").is_none());
        let none = encode([].into_iter(), b"/project");
        assert!(decode(&none, b"/project").is_some_and(|pack| pack.is_empty()));
    }
}
