//! The types editors read at the ranges of a module, equal ones kept once:
//! most names of a module have one of a few types.

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use super::Range;
use crate::types::ty::{ArrowStage, Effects, Row, Type};
use crate::types::{Atom, Elem};

/// The type at each range.
#[derive(Debug, Clone, Default)]
pub struct TypesAt(HashMap<Range, Arc<Type>>);

impl TypesAt {
    // asked as the maps beside it are
    #[allow(clippy::trivially_copy_pass_by_ref)]
    pub fn get(&self, at: &Range) -> Option<&Type> {
        self.0.get(at).map(|ty| &**ty)
    }

    pub fn iter(&self) -> impl Iterator<Item = (&Range, &Type)> {
        self.0.iter().map(|(at, ty)| (at, &**ty))
    }

    pub fn keys(&self) -> impl Iterator<Item = &Range> {
        self.0.keys()
    }

    pub fn values(&self) -> impl Iterator<Item = &Type> {
        self.0.values().map(|ty| &**ty)
    }

    pub(super) fn insert(&mut self, at: Range, ty: Arc<Type>) {
        self.0.insert(at, ty);
    }

    pub(super) fn retain(&mut self, mut keep: impl FnMut(&Range) -> bool) {
        self.0.retain(|at, _| keep(at));
    }

    /// Adds the types of `other`, shared with it.
    pub fn extend(&mut self, other: &Self) {
        (self.0).extend(other.0.iter().map(|(at, ty)| (*at, Arc::clone(ty))));
    }
}

/// The types of one module met so far.
#[derive(Default)]
pub(super) struct Shared(HashSet<(Arc<Type>, Notes)>);

impl Shared {
    /// `ty`, or the same type met before.
    pub(super) fn share(&mut self, ty: Type) -> Arc<Type> {
        let mut notes = Notes::default();
        let exact = notes.read(&ty, &mut 0);
        let ty = Arc::new(ty);
        if !exact {
            return ty;
        }
        let key = (ty, notes);
        if let Some((met, _)) = self.0.get(&key) {
            return Arc::clone(met);
        }
        let ty = Arc::clone(&key.0);
        self.0.insert(key);
        ty
    }
}

/// What a type says that its equality leaves out, by the place of the node
/// that says it.
#[derive(Default, PartialEq, Eq, Hash)]
struct Notes(Vec<(u32, Note)>);

#[derive(PartialEq, Eq, Hash)]
enum Note {
    Param(Box<str>),
    Runtime,
    Direct,
    Elided,
}

impl Notes {
    /// Reads the notes of `ty`; false when it holds something else that
    /// equality leaves out, or a variable that is not solved.
    fn read(&mut self, ty: &Type, at: &mut u32) -> bool {
        let node = *at;
        *at += 1;
        let plain = match ty {
            Type::Fun {
                param_name,
                effects,
                stage,
                ..
            } => {
                if let Some(name) = &param_name.0 {
                    self.0.push((node, Note::Param(name.clone())));
                }
                if let ArrowStage::Runtime = stage {
                    self.0.push((node, Note::Runtime));
                }
                if effects.as_ref().is_some_and(|e| e.direct) {
                    self.0.push((node, Note::Direct));
                }
                !matches!(stage, ArrowStage::Widened(_)) && effects.as_deref().is_none_or(settled)
            }
            Type::Captured { elided, .. } => {
                if !elided.is_no() {
                    self.0.push((node, Note::Elided));
                }
                true
            }
            Type::Record(row) | Type::Row(row) => named(row),
            Type::Without { gone, .. } => gone.iter().all(is_named),
            Type::Con { .. }
            | Type::Var(_)
            | Type::Symbol(_)
            | Type::App { .. }
            | Type::Erased(_)
            | Type::Tuple(_)
            | Type::Union(..)
            | Type::Bounded { .. }
            | Type::Skolem(_)
            | Type::Error => true,
            Type::Index(_) | Type::Forall { .. } | Type::Exists { .. } | Type::Meta(_) => false,
        };
        let mut exact = plain;
        ty.for_each_child(&mut |child| exact = exact && self.read(child, at));
        exact
    }
}

fn settled(effects: &Effects) -> bool {
    effects.provides.is_none()
        && effects.widened_from_pure.is_none()
        && effects.written.get().is_none()
}

fn named(row: &Row) -> bool {
    row.written.get().is_none()
        && (row.entries.iter().map(|(label, _)| label))
            .chain(row.optional_slice())
            .all(is_named)
}

/// Whether the label names no variable still to be solved.
fn is_named(label: &Elem) -> bool {
    match label {
        Elem::Capture(atom) | Elem::Error(atom) | Elem::Service(atom) => {
            !matches!(atom, Atom::Meta(_))
        }
        Elem::Provided(inner) => is_named(inner),
        Elem::Named(_) | Elem::Live | Elem::Owner | Elem::ProvidedAny => true,
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use super::Shared;
    use crate::types::ty::{ArrowStage, ParamName, Type};

    fn arrow(param_name: ParamName, stage: ArrowStage) -> Type {
        let var = || Box::new(Type::Var("a".into()));
        Type::Fun {
            param_name,
            param: var(),
            effects: None,
            stage,
            result: var(),
        }
    }

    #[test]
    fn equal_types_are_shared_only_with_the_same_notes() {
        let mut shared = Shared::default();
        let bare = shared.share(arrow(ParamName::none(), ArrowStage::Pure));
        let again = shared.share(arrow(ParamName::none(), ArrowStage::Pure));
        let named = shared.share(arrow(ParamName::some("x"), ArrowStage::Pure));
        let runtime = shared.share(arrow(ParamName::none(), ArrowStage::Runtime));
        assert!(Arc::ptr_eq(&bare, &again));
        assert!(!Arc::ptr_eq(&bare, &named), "a hover writes the name");
        assert!(!Arc::ptr_eq(&bare, &runtime));
        assert_eq!(named.as_ref(), bare.as_ref(), "equality leaves it out");
    }
}
