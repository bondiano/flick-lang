//! What a module reads of the built-in modules by name. Every check knows all
//! of them without an import, so an edit of one would reach every module.

use std::borrow::Cow;
use std::collections::{BTreeMap, HashMap};

#[cfg(test)]
use super::Shown;
use super::facts::{MODE, Setting, WORLD};
use super::queries::Names;
#[cfg(test)]
use super::reads::pruned;
use super::reads::{Parts, Words};
use super::{Checking, Interface, Loaded, types};
use crate::parallel::parallel;
use crate::query::{Fingerprint, Query, Reads, Stopped};
use crate::types::lang;
use crate::world::PerWorld;

/// The built-in modules taken apart: all they say but their values, and the
/// values of each name.
struct BuiltIn {
    rest: Fingerprint,
    values: HashMap<String, Fingerprint>,
}

impl BuiltIn {
    fn of(interfaces: &[Interface]) -> Self {
        let all: Vec<usize> = (0..interfaces.len()).collect();
        let parts = parallel(&all, |i| Parts::of(&interfaces[i]));
        let mut rest = vec![
            types::packages_outline().to_le_bytes().to_vec(),
            format!("{:?}", lang::table()).into_bytes(),
        ];
        let mut values: BTreeMap<String, Vec<u8>> = BTreeMap::new();
        for (interface, parts) in interfaces.iter().zip(parts) {
            rest.push(interface.module.clone().into_bytes());
            // one that has no parts is of use to nobody by a name
            let Some(parts) = parts else {
                rest.push(serde_json::to_vec(interface).unwrap_or_default());
                continue;
            };
            rest.push(parts.rest.0.to_vec());
            for (name, value) in parts.values {
                let of = values.entry(name).or_default();
                of.extend(interface.module.as_bytes());
                of.extend(value.0);
            }
        }
        Self {
            rest: Fingerprint::of_parts(rest.iter().map(Vec::as_slice)),
            values: (values.into_iter())
                .map(|(name, of)| (name, Fingerprint::of(&of)))
                .collect(),
        }
    }

    fn known(stages_by_class: bool) -> &'static Self {
        static KNOWN: [PerWorld<BuiltIn>; 2] = [PerWorld::new(), PerWorld::new()];
        KNOWN[usize::from(stages_by_class)]
            .get_or_init(|| Self::of(types::builtins_of(stages_by_class)))
    }

    /// What tells two sets of them apart for a module that has `words`.
    fn seen_by(&self, words: &Words) -> Fingerprint {
        let mut seen: Vec<(&str, &Fingerprint)> = (words.iter())
            .filter_map(|word| Some((word, self.values.get(word)?)))
            .collect();
        seen.sort_unstable();
        let seen = seen
            .iter()
            .flat_map(|(name, of)| [name.as_bytes(), &of.0[..]]);
        Fingerprint::of_parts([&self.rest.0[..]].into_iter().chain(seen))
    }
}

/// What the module at a path can tell of the built-in ones.
pub(super) struct World;

impl<'a> Query<Checking<'a>> for World {
    type Value = Fingerprint;
    const NAME: &'static str = "world";
    const VERSION: u32 = 1;

    fn run(reads: &Reads<'_, Checking<'a>>, path: &str) -> Result<Fingerprint, Stopped> {
        reads.fingerprint::<Setting>(WORLD)?;
        reads.fingerprint::<Setting>(MODE)?;
        let words = reads.get::<Names>(path)?;
        Ok(BuiltIn::known(reads.context.stages_by_class).seen_by(&words))
    }

    fn fingerprint(value: &Fingerprint) -> Option<Fingerprint> {
        Some(*value)
    }
}

impl Checking<'_> {
    /// The built-in modules for the check of `loaded`; in a test that shows it
    /// only what it depends on, those.
    pub(in crate::project::load) fn builtins_for(
        &self,
        loaded: &Loaded,
    ) -> Cow<'static, [Interface]> {
        let all = types::builtins_of(self.stages_by_class);
        #[cfg(test)]
        if (self.cache).is_some_and(|cache| cache.shown == Shown::Named)
            && self.takes_by_name(loaded)
        {
            let words = Words::of(self.text_of(loaded));
            return all.iter().map(|one| pruned(one, &words)).collect();
        }
        let _ = loaded;
        Cow::Borrowed(all)
    }
}
