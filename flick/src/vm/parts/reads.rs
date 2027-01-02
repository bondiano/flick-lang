//! What was read of other modules while something was made, kept beside it:
//! it is still right while all that it read is the same.

use std::collections::{BTreeMap, HashMap};
use std::sync::LazyLock;

use flick_core::repl::memory_lower::apart::{Digests, Part, Read};
use serde::{Deserialize, Serialize};

pub(super) type Lazy<'a, T> = LazyLock<T, Box<dyn FnOnce() -> T + Send + 'a>>;

/// What a module tells the others.
pub(super) struct Told<'a> {
    /// One digest of all `digests`, without and with those of the code.
    pub all: [u64; 2],
    pub digests: Lazy<'a, Digests>,
}

/// What each module of the project tells, by their names.
pub(super) type Tells<'a> = HashMap<&'a str, Told<'a>>;

/// A name of another module that was read, with its digest then.
#[derive(Serialize, Deserialize)]
pub(super) struct Known(String, String, Part, u64);

/// The modules that were read, and whether their code was, each with the
/// digest of all it told then. While that stays, nobody has to look at names.
#[derive(Default, Serialize, Deserialize)]
pub(super) struct Seen(BTreeMap<String, (bool, u64)>);

fn told(tells: &Tells<'_>, module: &str, name: &str, part: Part) -> u64 {
    let told = tells.get(module);
    told.map_or(0, |told| told.digests.of(name, part))
}

fn all(tells: &Tells<'_>, module: &str, code: bool) -> u64 {
    tells
        .get(module)
        .map_or(0, |told| told.all[usize::from(code)])
}

impl Known {
    pub(super) fn new(read: &Read, tells: &Tells<'_>) -> Self {
        let digest = told(tells, &read.module, &read.name, read.of);
        Self(read.module.clone(), read.name.clone(), read.of, digest)
    }

    pub(super) fn holds(&self, tells: &Tells<'_>) -> bool {
        let Self(module, name, part, digest) = self;
        told(tells, module, name, *part) == *digest
    }
}

impl Seen {
    pub(super) fn add(&mut self, read: &Read) {
        let code = read.of == Part::Code;
        if let Some((known, _)) = self.0.get_mut(&read.module) {
            *known |= code;
        } else {
            self.0.insert(read.module.clone(), (code, 0));
        }
    }

    /// The same modules as they are now.
    pub(super) fn now(&self, tells: &Tells<'_>) -> Self {
        let now = self.0.iter().map(|(module, (code, _))| {
            let digest = all(tells, module, *code);
            (module.clone(), (*code, digest))
        });
        Self(now.collect())
    }

    pub(super) fn holds(&self, tells: &Tells<'_>) -> bool {
        let mut seen = self.0.iter();
        seen.all(|(module, (code, digest))| all(tells, module, *code) == *digest)
    }
}

/// Puts `bytes` with their length behind `out`.
pub(super) fn put(out: &mut Vec<u8>, bytes: &[u8]) {
    out.extend((bytes.len() as u64).to_le_bytes());
    out.extend(bytes);
}

/// Takes what [`put`] put at the start of `bytes`.
pub(super) fn take<'a>(bytes: &mut &'a [u8]) -> Option<&'a [u8]> {
    let (length, rest) = bytes.split_first_chunk::<8>()?;
    let length = usize::try_from(u64::from_le_bytes(*length)).ok()?;
    let (taken, rest) = rest.split_at_checked(length)?;
    *bytes = rest;
    Some(taken)
}
