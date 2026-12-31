//! What a module reads of another by name. A check finds the value of another
//! module only by a name its text has, so it depends on those values and on
//! what is no value: types, classes, instances. Forms that take a module
//! whole, as one packed against a signature, read all of it.

use std::collections::{BTreeMap, HashSet};
use std::mem;
use std::sync::Arc;
#[cfg(test)]
use std::sync::atomic::Ordering;

use flick_plugin::snake;

use crate::iface::{self, Export};
use crate::query::Fingerprint;
use crate::types::{implicit_package_of, lang};

use super::{Checking, Decl, Interface, K, Loaded, Node, comparable_copy};

/// The words of a text, those of its comments and strings too: each name it
/// has is among them, whatever syntax it stands in. With them are the names
/// of values that the compiler itself looks for.
pub(super) struct Words(HashSet<Box<str>>);

/// The values that a check may ask for although no text names them.
const UNWRITTEN: [&str; 3] = ["identity", "json", "with_default"];

fn in_word(c: char) -> bool {
    matches!(c, '_' | '\'') || c.is_alphanumeric()
}

impl Words {
    pub(super) fn of(text: &str) -> Self {
        let words = text.split(|c| !in_word(c)).filter(|word| !word.is_empty());
        let words: HashSet<&str> = words.chain(UNWRITTEN).collect();
        // the codec of a type is the value named after it
        let codecs = (words.iter())
            .filter(|word| word.starts_with(char::is_uppercase))
            .map(|ty| snake(ty).into());
        Self(
            codecs
                .chain(words.iter().map(|word| (*word).into()))
                .collect(),
        )
    }

    pub(super) fn fingerprint(&self) -> Fingerprint {
        let mut words: Vec<&str> = self.iter().collect();
        words.sort_unstable();
        Fingerprint::of_parts(words.into_iter().map(str::as_bytes))
    }

    pub(super) fn has(&self, name: &str) -> bool {
        self.0.contains(name)
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = &str> {
        self.0.iter().map(|word| &**word)
    }
}

/// The fingerprints of what an interface says: of each value, and of all the
/// rest at once.
pub(super) struct Parts {
    pub(super) rest: Fingerprint,
    pub(super) values: Vec<(String, Fingerprint)>,
}

impl Parts {
    /// None for an interface that a digest does not cover, as one of a
    /// module template.
    pub(super) fn of(interface: &Interface) -> Option<Self> {
        if interface.parameterized.is_some() || interface.template.is_some() {
            return None;
        }
        let (rest, values) = split(interface);
        let told = |part: &Interface| Some(Fingerprint::of(&serde_json::to_vec(part).ok()?));
        // a check goes on to the modules that any of the types mention, when it
        // has not begun with them
        let mut mentioned: Vec<String> = (iface::support::dependencies(interface).into_iter())
            .map(|entity| entity.module)
            .filter(|of| *of != interface.module && implicit_package_of(of).is_none())
            .collect();
        mentioned.dedup();
        let rest = told(&rest)?;
        let rest = [&rest.0[..]].into_iter();
        Some(Self {
            rest: Fingerprint::of_parts(rest.chain(mentioned.iter().map(String::as_bytes))),
            values: (values.into_iter())
                .map(|(name, value)| Some((name, told(&value)?)))
                .collect::<Option<_>>()?,
        })
    }

    pub(super) fn fingerprint(&self) -> Fingerprint {
        self.seen_by(|_| true)
    }

    /// What tells apart two interfaces for a module that has only the names
    /// `has` says.
    pub(super) fn seen_by(&self, has: impl Fn(&str) -> bool) -> Fingerprint {
        let values = self.values.iter().filter(|(name, _)| has(name));
        Fingerprint::of_parts(
            [&self.rest.0[..]]
                .into_iter()
                .chain(values.flat_map(|(name, value)| [name.as_bytes(), &value.0[..]])),
        )
    }
}

/// `interface` without its values, and each value by its name as an interface
/// of its own. A value the compiler finds by more than its name stays.
pub(super) fn split(interface: &Interface) -> (Interface, BTreeMap<String, Interface>) {
    fn deal<T>(
        rest: &mut Interface,
        values: &mut BTreeMap<String, Interface>,
        rows: fn(&mut Interface) -> &mut Vec<T>,
        name: fn(&T) -> &str,
    ) {
        for row in mem::take(rows(rest)) {
            let of = values.get_mut(name(&row)).unwrap_or(rest);
            rows(of).push(row);
        }
    }

    let mut rest = Arc::unwrap_or_clone(comparable_copy(interface));
    // a role and the pure form of a value stand for names no text has
    let tagged = interface.tags.values().flatten().map(|(name, _)| name);
    let helpers = (interface.pure_impls.iter()).flat_map(|(_, helpers)| helpers);
    let found: HashSet<&str> = tagged
        .chain(helpers.map(|(name, _)| name))
        .map(String::as_str)
        .chain(lang::table().values_of(&interface.module))
        .collect();
    let alone = |export: &&Export| {
        let name = &export.entity.name;
        matches!(export.decl, Decl::Let | Decl::Foreign | Decl::Blocked)
            && name.chars().all(in_word)
            && !found.contains(name.as_str())
    };
    let mut values: BTreeMap<String, Interface> = (interface.exports.iter().filter(alone))
        .map(|export| (export.entity.name.clone(), Interface::default()))
        .collect();
    let own = &mut values;
    deal(&mut rest, own, |i| &mut i.exports, |e| &e.entity.name);
    deal(&mut rest, own, |i| &mut i.suspended, |(name, _)| name);
    deal(&mut rest, own, |i| &mut i.passes, |(name, _)| name);
    deal(&mut rest, own, |i| &mut i.lends, |(name, ..)| name);
    deal(&mut rest, own, |i| &mut i.pure_impls, |(name, _)| name);
    deal(&mut rest, own, |i| &mut i.params, |(name, _)| name);
    (rest, values)
}

/// `interface` without the values that `words` has no names of.
#[cfg(test)]
pub(super) fn pruned(interface: &Interface, words: &Words) -> Interface {
    let (_, values) = split(interface);
    let shown = |name: &str| words.has(name) || !values.contains_key(name);
    let mut seen = interface.clone();
    seen.exports.retain(|e| shown(&e.entity.name));
    seen.suspended.retain(|(name, _)| shown(name));
    seen.passes.retain(|(name, _)| shown(name));
    seen.lends.retain(|(name, ..)| shown(name));
    seen.pure_impls.retain(|(name, _)| shown(name));
    seen.params.retain(|(name, _)| shown(name));
    seen
}

impl Checking<'_> {
    #[cfg(test)]
    pub(super) fn stop_at(&self, loaded: &Loaded) {
        let at = self.cache.and_then(|cache| cache.stops_at.as_ref());
        if at == Some(&loaded.path) {
            let stop = self.stop.expect("a run that can stop");
            stop.store(true, Ordering::Relaxed);
        }
    }

    /// Whether the check of `loaded` finds the values of other modules by
    /// names of its text alone.
    pub(super) fn takes_by_name(&self, loaded: &Loaded) -> bool {
        loaded.virtual_of.is_none()
            && loaded.scope_of.is_none()
            && loaded.member_of.is_none()
            && loaded.syntax.applications.is_empty()
            && loaded.syntax.inline_imports.is_empty()
            && !loaded.has_proofs()
            && !loaded.has_laws()
            && !self.proves_contracts(loaded)
            && !takes_modules(&loaded.parse.tree)
            && !(loaded.expansion.as_ref()).is_some_and(|expansion| takes_modules(&expansion.tree))
    }
}

/// Whether some code under `node` has to do with a module as a whole.
fn takes_modules(node: &Node) -> bool {
    matches!(
        node.kind,
        K::InlineModuleDecl
            | K::ModuleApplyDecl
            | K::ModuleParam
            | K::ModuleParamGroup
            | K::ModuleResult
            | K::ModuleSignatureArrow
            | K::ModuleSignatureBinder
            | K::ModuleSignatureParen
            | K::ModuleSignatureRefinement
            | K::ModuleTypeEquality
            | K::ModuleMember
            | K::ModuleApplyExpr
            | K::ModuleParamExpr
            | K::ModuleParenExpr
            | K::ModuleAnnotExpr
            | K::ModuleTypeDecl
            | K::ModuleTypeMember
            | K::ModuleNominalMember
            | K::ModuleInstanceReq
            | K::PackExpr
            | K::UnpackExpr
    ) || node.nodes().any(takes_modules)
}

#[cfg(test)]
mod tests {
    use super::split;
    use crate::types::{builtins, lang};

    /// What the compiler finds without a name in the text is in no value alone.
    #[test]
    fn a_role_and_a_pure_form_are_read_by_every_importer() {
        let mut found = 0;
        for interface in builtins() {
            let (_, values) = split(interface);
            let forms = (interface.pure_impls.iter()).flat_map(|(_, forms)| forms);
            let forms = forms.map(|(name, _)| name.as_str());
            for name in lang::table().values_of(&interface.module).chain(forms) {
                assert!(!values.contains_key(name), "{}.{name}", interface.module);
                found += 1;
            }
        }
        assert!(found > 50, "{found} of them");
    }
}
