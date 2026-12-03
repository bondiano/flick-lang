//! A value whose type holds a type-level call that waits on its type
//! parameters takes the call's answer as one more, hidden, type parameter.
//! A use passes what the call reduces to there, and the value's body sees
//! the parameter wherever it sees the call: `pick : ElemOrSelf t -> t ->
//! ElemOrSelf t` is compiled as `forall t e. e -> t -> e`, and `pick 5 [1, 2]`
//! passes `t := List Int, e := Int`.

use crate::types::Checker;
use crate::types::ir_types::{is_layout_kind, peel_scheme};
use crate::types::kinds::Kind;
use crate::types::ty::{Fun, Index, Type};

use super::waits;

impl Checker<'_> {
    /// The calls of `scheme` that wait and stand for a runtime type, in the
    /// order of the hidden parameters they become.
    pub(in crate::types) fn hidden_calls(&self, scheme: &Type) -> Vec<Type> {
        let mut calls = Vec::new();
        collect(scheme, &mut calls);
        calls.retain(|call| self.has_layout(call));
        calls.sort_by_cached_key(|call| self.show(call));
        calls
    }

    /// `args`, the instantiation of `scheme` at a use, with the hidden
    /// parameters after them.
    pub(in crate::types) fn with_hidden_args(
        &self,
        scheme: &Type,
        mut args: Vec<(Kind, Type)>,
    ) -> Vec<(Kind, Type)> {
        let calls = self.hidden_calls(scheme);
        if calls.is_empty() {
            return args;
        }
        let (vars, _, _) = peel_scheme(scheme);
        let subst: Vec<(String, Type)> = vars
            .iter()
            .zip(&args)
            .map(|(v, (_, ty))| (v.name.clone(), ty.clone()))
            .collect();
        args.extend(calls.iter().map(|c| (Kind::Type, c.substitute(&subst))));
        args
    }

    /// Whether a call's answer is a runtime type; one whose kind is unknown
    /// counts, so that it is never left unbound.
    fn has_layout(&self, call: &Type) -> bool {
        let Type::Index(index) = call else {
            return false;
        };
        let Index::Apply {
            fun: Fun::Let { module, name },
            args,
        } = &**index
        else {
            return true;
        };
        let Some(def) = self.env.type_def(module, name) else {
            return true;
        };
        let mut kind = &def.kind;
        for _ in args {
            match kind {
                Kind::Arrow(_, result) | Kind::Fun(_, result) => kind = result,
                _ => return true,
            }
        }
        is_layout_kind(kind)
    }
}

/// The outermost calls in `ty` that wait, each once.
fn collect(ty: &Type, out: &mut Vec<Type>) {
    if waits(ty) {
        if !out.contains(ty) {
            out.push(ty.clone());
        }
        return;
    }
    ty.for_each_child(&mut |child| collect(child, out));
}
