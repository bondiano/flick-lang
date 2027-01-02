//! The build cache and the artifact manifest. A cache key hashes every
//! input a build depends on, each labeled, so that two different sets of
//! inputs never share a key by concatenation. A cache miss only costs time:
//! the cached artifacts are exactly what the build would write.

#[cfg(feature = "native-project")]
use super::lock::LockedBackend;
#[cfg(feature = "native-project")]
use crate::ir::identity::ActionKey;
use crate::parallel::parallel;
use crate::query::Fingerprint;
use serde::{Deserialize, Serialize};

/// Directory of the cache, the run generations and the manifest.
pub const DIR: &str = ".flick";

/// The artifacts a build wrote, relative to its output directory, so that
/// `flick clean` removes them and nothing else.
pub const MANIFEST: &str = ".flick/artifacts.json";

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Manifest {
    /// Output directories, relative to the project root, each with its files.
    pub outputs: Vec<(String, Vec<String>)>,
}

impl Manifest {
    /// Records the files of one output directory, replacing what an earlier
    /// build recorded for it.
    pub fn record(&mut self, out_dir: &str, files: Vec<String>) {
        self.outputs.retain(|(dir, _)| dir != out_dir);
        self.outputs.push((out_dir.to_owned(), files));
        self.outputs.sort();
    }
}

/// Inputs of a cache key, each with a label naming what it is.
#[derive(Debug, Default)]
pub struct Key {
    parts: Vec<(String, Vec<u8>)>,
}

impl Key {
    pub fn add(&mut self, label: impl Into<String>, bytes: impl Into<Vec<u8>>) {
        self.parts.push((label.into(), bytes.into()));
    }

    /// The key: a digest over the sorted parts, each a label and the digest
    /// of its bytes.
    pub fn finish(self) -> String {
        self.signed().0
    }

    /// Computes the typed action address of a named provider and its complete labeled inputs.
    #[cfg(feature = "native-project")]
    pub fn action_key(self, provider: &str) -> ActionKey {
        self.address(provider, None)
    }

    /// Keys emission on the selected backend's ID, version and exact component in addition to inputs.
    #[cfg(feature = "native-project")]
    pub fn backend_action_key(self, provider: &str, pin: &LockedBackend) -> ActionKey {
        self.address(provider, Some(pin))
    }

    #[cfg(feature = "native-project")]
    fn address(mut self, provider: &str, backend: Option<&LockedBackend>) -> ActionKey {
        use ciborium::Value;

        self.parts.sort();
        let inputs: Vec<_> = self
            .parts
            .into_iter()
            .map(|(label, bytes)| {
                (
                    label,
                    Value::Bytes(blake3::hash(&bytes).as_bytes().to_vec()),
                )
            })
            .collect();
        let pin = backend.map(|b| (&b.id, &b.version, &b.sha256));
        let mut payload = Vec::new();
        ciborium::into_writer(&(provider, pin, inputs), &mut payload)
            .expect("fixed action inputs are CBOR encodable");
        ActionKey::from_payload(&payload)
    }

    /// A collision-resistant action key for data exchanged between stores.
    #[cfg(feature = "native-project")]
    pub fn sha256(mut self) -> String {
        use sha2::{Digest, Sha256};
        self.parts.sort();
        let mut hash = Sha256::new();
        hash.update(b"flick/checked-package/action/v1\0");
        for (label, bytes) in self.parts {
            for part in [label.as_bytes(), bytes.as_slice()] {
                hash.update((part.len() as u64).to_le_bytes());
                hash.update(part);
            }
        }
        format!("{:x}", hash.finalize())
    }

    /// [`Key::finish`], with the digest of each part by its label: what
    /// tells which input differs between two keys.
    pub fn signed(mut self) -> (String, Vec<(String, String)>) {
        self.parts.sort();
        let digest = |at: usize| Fingerprint::of(&self.parts[at].1).to_string();
        let all: Vec<usize> = (0..self.parts.len()).collect();
        // the files of a whole project, not the few parts of one module
        let digests = if all.len() > 64 {
            parallel(&all, digest)
        } else {
            all.into_iter().map(digest).collect()
        };
        let labels = self.parts.into_iter().map(|(label, _)| label);
        let parts: Vec<(String, String)> = labels.zip(digests).collect();
        let chunks = (parts.iter()).flat_map(|(label, part)| [label.as_bytes(), part.as_bytes()]);
        (Fingerprint::of_parts(chunks).to_string(), parts)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn key(parts: &[(&str, &str)]) -> String {
        let mut k = Key::default();
        for (label, bytes) in parts {
            k.add(*label, bytes.as_bytes());
        }
        k.finish()
    }

    #[test]
    fn a_key_follows_every_input_and_not_their_order() {
        let base = key(&[("config", "a"), ("profile", "debug")]);
        assert_eq!(base, key(&[("profile", "debug"), ("config", "a")]));
        assert_ne!(base, key(&[("config", "a"), ("profile", "release")]));
        assert_ne!(base, key(&[("config", "ab"), ("profile", "debug")]));
        // moving a byte between parts changes the key
        assert_ne!(
            key(&[("x", "ab"), ("y", "")]),
            key(&[("x", "a"), ("y", "b")])
        );
    }

    #[test]
    fn the_manifest_keeps_one_entry_per_output() {
        let mut m = Manifest::default();
        m.record("dist", vec!["a.js".into()]);
        m.record("dist", vec!["b.js".into()]);
        assert_eq!(
            m.outputs,
            vec![("dist".to_owned(), vec!["b.js".to_owned()])]
        );
    }
}
