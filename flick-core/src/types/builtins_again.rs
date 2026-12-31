//! Checks the built-in modules after an edit of some of them: another module,
//! whose check read nothing that changed, is taken from an earlier run.

use std::collections::HashMap;

use serde::{Deserialize, Serialize};

use super::lazy::check_builtin_step;
use super::parallel::check_after;
use super::{builtin_sources, builtins_of, install_builtins, problem_of};
use crate::iface::Interface;
use crate::parallel::parallel;
use crate::plugin::derive::builtin_expansion;
use crate::query::Fingerprint;
use crate::source::SourceMap;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::env::Builtins;
use crate::types::implicit::packages_outline;
use crate::types::named::{Parts, Words, takes_modules};
use crate::types::{BuiltinCheckMode, NativeOverrideEnv, lang};
use crate::world::PerWorld;
use crate::{resolve, syntax};

/// What the check of a built-in module read: a later one that would read the
/// same finds the same.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct BuiltinRead {
    /// It finds the values of the modules before it by names of its text alone.
    by_name: bool,
    /// The compiler adds declarations to its text.
    generates: bool,
    /// Of its text and of all it can tell of the modules before it.
    key: Fingerprint,
}

/// Built-in modules, taken apart for those that come after them.
pub(crate) struct Before {
    /// All that every module after them reads.
    rest: Fingerprint,
    /// With all their values.
    whole: Fingerprint,
    /// The values of each name.
    values: HashMap<String, Fingerprint>,
}

impl Before {
    fn new() -> Self {
        let table = format!("{:?}", lang::table());
        let rest = Fingerprint::of_parts([&packages_outline().to_le_bytes()[..], table.as_bytes()]);
        Self {
            rest,
            whole: rest,
            values: HashMap::new(),
        }
    }

    fn of(interfaces: &[Interface]) -> Self {
        let mut before = Self::new();
        for (interface, parts) in interfaces.iter().zip(all_parts(interfaces)) {
            before.add(interface, parts.as_ref());
        }
        before
    }

    /// `interface` with its parts; without them it is of use to nobody by a
    /// name.
    fn add(&mut self, interface: &Interface, parts: Option<&Parts>) {
        let module = interface.module.as_bytes();
        let then =
            |known: Fingerprint, more: &[u8]| Fingerprint::of_parts([&known.0[..], module, more]);
        let Some(parts) = parts else {
            let all = serde_json::to_vec(interface).unwrap_or_default();
            self.rest = then(self.rest, &all);
            self.whole = then(self.whole, &all);
            return;
        };
        self.rest = then(self.rest, &parts.rest.0);
        self.whole = then(self.whole, &parts.fingerprint().0);
        for (name, value) in &parts.values {
            let known = self.values.get(name).copied();
            let known = known.unwrap_or(Fingerprint([0; 16]));
            self.values.insert(name.clone(), then(known, &value.0));
        }
    }

    /// The built-in modules of this world.
    pub(crate) fn all(stages_by_class: bool) -> &'static Self {
        ALL[usize::from(stages_by_class)].get_or_init(|| Self::of(builtins_of(stages_by_class)))
    }

    /// What tells two sets of them apart for a module that has `words`.
    pub(crate) fn seen_by(&self, words: &Words) -> Fingerprint {
        let mut seen: Vec<(&str, &Fingerprint)> = (words.iter())
            .filter_map(|word| Some((word, self.values.get(word)?)))
            .collect();
        seen.sort_unstable();
        let seen = seen
            .iter()
            .flat_map(|(name, of)| [name.as_bytes(), &of.0[..]]);
        Fingerprint::of_parts([&self.rest.0[..]].into_iter().chain(seen))
    }

    /// What the module `name` of `text` reads after them.
    fn read_by(&self, (name, text): (&str, &str), own: &Own) -> BuiltinRead {
        let seen = match own.by_name {
            true => self.seen_by(&own.words),
            false => self.whole,
        };
        BuiltinRead {
            by_name: own.by_name,
            generates: own.generates,
            key: Fingerprint::of_parts([name.as_bytes(), text.as_bytes(), &seen.0]),
        }
    }
}

static ALL: [PerWorld<Before>; 2] = [PerWorld::new(), PerWorld::new()];

/// What each built-in module of this world read, once a host has said or
/// found it.
static READ: [PerWorld<Vec<BuiltinRead>>; 2] = [PerWorld::new(), PerWorld::new()];

pub fn builtin_reads(stages_by_class: bool) -> Option<&'static [BuiltinRead]> {
    READ[usize::from(stages_by_class)].get().map(Vec::as_slice)
}

fn all_parts(interfaces: &[Interface]) -> Vec<Option<Parts>> {
    let places: Vec<usize> = (0..interfaces.len()).collect();
    parallel(&places, |i| Parts::of(&interfaces[i]))
}

/// What the text of a module says of how it reads others.
struct Own {
    by_name: bool,
    generates: bool,
    /// Those of the generated declarations too.
    words: Words,
}

impl Own {
    fn of((name, text): (&str, &str)) -> Self {
        let file = SourceMap::default().add("<builtin>", text);
        let parse = syntax::parse(text, file);
        let syntax = resolve::module_syntax(&parse.tree, text, file);
        let (expansion, _) = builtin_expansion(text, file, &parse.tree, name, &syntax);
        let whole = |tree: &Node| takes_modules(tree) || proves(tree);
        Self {
            by_name: syntax.applications.is_empty()
                && syntax.inline_imports.is_empty()
                && !whole(&parse.tree)
                && !expansion.as_ref().is_some_and(|e| whole(&e.tree)),
            generates: expansion.is_some(),
            words: Words::of(expansion.as_ref().map_or(text, |e| &e.text)),
        }
    }

    /// Of a module of which an earlier run says `read`, for the same text.
    fn known(read: &BuiltinRead, source: (&str, &str)) -> Self {
        if read.generates {
            return Self::of(source);
        }
        Self {
            by_name: read.by_name,
            generates: false,
            words: Words::of(source.1),
        }
    }
}

/// Whether a check of `node` proves something, for which it may read any of
/// the modules before.
fn proves(node: &Node) -> bool {
    matches!(node.kind, K::ProofDecl | K::LawDecl) || node.nodes().any(proves)
}

/// What the first built-in modules read, and what a later one can tell of them.
struct Reads {
    before: Before,
    read: Vec<BuiltinRead>,
    /// The parts and the text of the modules that come next, where an earlier
    /// run says them.
    kept: Vec<Option<(Option<Parts>, Own)>>,
}

impl Reads {
    /// Goes on to all of `done`, the first modules.
    fn follow(&mut self, done: &[Interface]) {
        let sources = builtin_sources();
        let next = self.read.len()..done.len();
        let new: Vec<usize> = (next.clone().filter(|&i| self.kept[i].is_none())).collect();
        let found = parallel(&new, |i| (Parts::of(&done[i]), Own::of(sources[i])));
        for (i, found) in new.into_iter().zip(found) {
            self.kept[i] = Some(found);
        }
        for i in next {
            let (parts, own) = self.kept[i].take().expect("found above");
            self.read.push(self.before.read_by(sources[i], &own));
            self.before.add(&done[i], parts.as_ref());
        }
    }
}

/// Installs the interfaces of the built-in modules: those of `earlier`, the
/// modules of an earlier run in their order, whose check would read the same,
/// and new ones of the others, whose places it returns. They are found
/// without the bodies, which [`check_builtins_at`] checks.
pub fn take_builtins(stages_by_class: bool, earlier: Vec<(BuiltinRead, Interface)>) -> Vec<usize> {
    let sources = builtin_sources();
    let kept: Vec<usize> = (0..sources.len().min(earlier.len())).collect();
    let kept = parallel(&kept, |i| {
        let (read, interface) = &earlier[i];
        Some((Parts::of(interface), Own::known(read, sources[i])))
    });
    let mut reads = Reads {
        before: Before::new(),
        read: Vec::new(),
        kept,
    };
    reads.kept.resize_with(sources.len(), || None);

    // what a module reads says which ones are before it, so only the one of
    // the same place can be the same
    let mut earlier = earlier.into_iter();
    let mut done: Vec<Interface> = Vec::with_capacity(sources.len());
    let (mut known, mut learned) = (Builtins::default(), 0);
    let mut stale = Vec::new();
    for (i, &(name, text)) in sources.iter().enumerate() {
        if let Some((read, interface)) = earlier.next() {
            reads.follow(&done);
            let own = reads.kept[i].as_ref().map(|(_, own)| own);
            if own.is_some_and(|own| read == reads.before.read_by(sources[i], own)) {
                done.push(interface);
                continue;
            }
        }
        stale.push(i);
        reads.kept[i] = None;
        done[learned..].iter().for_each(|before| known.add(before));
        learned = i;
        done.push(check_builtin_step(
            name,
            text,
            sources,
            &done,
            &known,
            stages_by_class,
            true,
            false,
            BuiltinCheckMode::InterfaceOnly,
            NativeOverrideEnv::builtins(),
            &mut |_, _, _| {},
        ));
    }
    reads.follow(&done);
    install_builtins_read(stages_by_class, reads.read.into_iter().zip(done).collect());
    let _ = ALL[usize::from(stages_by_class)].set(reads.before);
    stale
}

/// [`install_builtins`] of modules with what each of them read.
pub fn install_builtins_read(stages_by_class: bool, modules: Vec<(BuiltinRead, Interface)>) {
    let (read, interfaces) = modules.into_iter().unzip();
    if install_builtins(stages_by_class, interfaces) {
        let _ = READ[usize::from(stages_by_class)].set(read);
    }
}

/// Checks the built-in modules at `places` in full, or says what the first
/// one of an implicit package that does not check says: a project or
/// `FLICK_STD_PATH` may name a package of another compiler. A core module that
/// does not check is still a bug of this one.
pub fn check_builtins_at(stages_by_class: bool, places: &[usize]) -> Result<(), String> {
    let interfaces = builtins_of(stages_by_class);
    let checked = check_after(interfaces, places, stages_by_class, true, &|_, _, _| ());
    (places.iter().zip(checked))
        .find_map(|(&i, mut checked)| problem_of(i, &mut checked.diagnostics, interfaces))
        .map_or(Ok(()), Err)
}

#[cfg(test)]
#[path = "builtins_again_tests.rs"]
mod tests;
