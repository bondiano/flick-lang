//! What a module reads of the built-in modules by name. Every check knows all
//! of them without an import, so an edit of one would reach every module.

use std::borrow::Cow;

#[cfg(test)]
use super::Shown;
use super::facts::{MODE, Setting, WORLD};
use super::queries::Names;
use super::{Checking, Interface, Loaded, types};
use crate::query::{Fingerprint, Query, Reads, Stopped};
#[cfg(not(slim))]
use crate::types::Before;
#[cfg(test)]
use crate::types::named::{Words, pruned};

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
        #[cfg(not(slim))]
        return Ok(Before::all(reads.context.stages_by_class).seen_by(&words));
        #[cfg(slim)]
        unreachable!("a web page asks for no names: {}", words.iter().count())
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
