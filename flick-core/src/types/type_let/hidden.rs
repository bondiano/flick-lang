//! A value whose type holds a type-level call that waits on its type
//! parameters takes the call's answer as one more, hidden, type parameter.
//! A use passes what the call reduces to there, and the value's body sees
//! the parameter wherever it sees the call: `pick : ElemOrSelf t -> t ->
//! ElemOrSelf t` is compiled as `forall t e. e -> t -> e`, and `pick 5 [1, 2]`
//! passes `t := List Int, e := Int`.
//!
//! A declared type whose fields, or whose opaque body, wait on such a call
//! over its parameters takes the answer the same way: `type Holder t =
//! Holder (ElemOrSelf t)` is compiled as a type of the parameters `t` and
//! `ElemOrSelf t`, and `Holder (List Int)` is `Holder (List Int) Int`.

use crate::iface::Namespace;
use crate::types::Checker;
use crate::types::env::Form;
use crate::types::gadt::scheme::built;
use crate::types::ir_types::{is_layout_kind, kind_params, peel_scheme};
use crate::types::kinds::Kind;
use crate::types::ty::{Fun, Index, Type};

use super::waits;

impl Checker<'_> {
    /// The calls of `scheme` that wait and stand for a runtime type, in the
    /// order of the hidden parameters they become.
    pub(in crate::types) fn hidden_calls(&self, scheme: &Type) -> Vec<Type> {
        let mut calls = Vec::new();
        self.collect_waiting(scheme, &mut calls, 0);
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

    /// The outermost calls in `ty` that wait, each once, with those the
    /// declared types in it wait on.
    fn collect_waiting(&self, ty: &Type, out: &mut Vec<Type>, depth: u8) {
        if depth > 64 {
            return;
        }
        if waits(ty) {
            self.add_call(self.reduce_calls(ty), out);
            return;
        }
        for call in self.waits_of(ty).unwrap_or_default() {
            self.collect_waiting(&self.reduce_calls(&call), out, depth + 1);
        }
        if let (Type::Con { module, name }, args) = ty.spine()
            && let Some(def) = self.env.type_def(module, name)
        {
            let kinds = kind_params(&def.kind);
            for (i, arg) in args.iter().enumerate() {
                // the kind of the parameter is the call's: `s - 1` in `Q (s - 1)` is a number
                if !waits(arg) || kinds.get(i).is_none_or(|kind| is_layout_kind(kind)) {
                    self.collect_waiting(arg, out, depth + 1);
                }
            }
            return;
        }
        ty.for_each_child(&mut |child| self.collect_waiting(child, out, depth + 1));
    }

    /// Adds `call` unless it is there: one call written in two ways is one
    /// parameter.
    fn add_call(&self, call: Type, calls: &mut Vec<Type>) {
        if !(calls.iter()).any(|known| self.same_call(known, &call) == Ok(true)) {
            calls.push(call);
        }
    }

    /// The calls the declared type at the head of `ty` waits on, for the
    /// arguments it is applied to; none when it is applied to fewer than
    /// its parameters and waits on any.
    pub(in crate::types) fn waits_of(&self, ty: &Type) -> Option<Vec<Type>> {
        let (Type::Con { module, name }, args) = ty.spine() else {
            return Some(Vec::new());
        };
        let Some(def) = self
            .env
            .type_def(module, name)
            .filter(|d| !d.waits.is_empty())
        else {
            return Some(Vec::new());
        };
        let arity = kind_params(&def.kind).len();
        let subst: Vec<(String, Type)> = (args.get(..arity)?.iter().enumerate())
            .map(|(i, arg)| (format!("${i}"), (*arg).clone()))
            .collect();
        Some(def.waits.iter().map(|w| w.substitute(&subst)).collect())
    }

    /// Gives each data type, error type and opaque alias of the module the
    /// calls over its parameters its fields or its body wait on; a type
    /// holding another of the module waits on what that one does too.
    pub(in crate::types) fn populate_waits(&mut self) {
        let names: Vec<String> = (self.env.own_types())
            .filter(|(_, d)| {
                matches!(
                    d.form,
                    Form::Adt { .. } | Form::Error | Form::Alias { opaque: true, .. }
                )
            })
            .map(|(name, _)| name.to_owned())
            .collect();
        for _ in 0..=names.len() {
            let mut changed = false;
            for name in &names {
                let found = self.own_waits(name);
                if let Some(def) = self.env.type_def_mut(name)
                    && def.waits != found
                {
                    def.waits = found;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }

    /// The calls the type `name` of the module waits on, over `$0`, `$1`, …
    fn own_waits(&self, name: &str) -> Vec<Type> {
        let Some(def) = self.env.type_def(&self.env.module, name) else {
            return Vec::new();
        };
        // each type its values hold, with what its variables are as parameters
        let mut parts: Vec<(Vec<(String, Type)>, &Type)> = Vec::new();
        match &def.form {
            Form::Alias { params, body, .. } => parts.push((positions(params.iter()), body)),
            Form::Adt { constructors, .. } => {
                for constructor in constructors {
                    let entity = self.env.entity(Namespace::Constructor, constructor);
                    if let Some(scheme) = self.env.value(&entity) {
                        parts.extend(fields(scheme));
                    }
                }
            }
            _ => {
                let entity = self.env.entity(Namespace::Constructor, name);
                if let Some(scheme) = self.env.value(&entity) {
                    parts.extend(fields(scheme));
                }
            }
        }
        let mut found = Vec::new();
        for (subst, part) in parts {
            let mut calls = Vec::new();
            self.collect_waiting(&self.reduce_calls(part), &mut calls, 0);
            for call in calls {
                let over_params = !call.contains(
                    &mut |t| matches!(t, Type::Var(v) if !subst.iter().any(|(p, _)| p == v)),
                );
                let call = call.substitute(&subst);
                if over_params && self.has_layout(&call) {
                    self.add_call(call, &mut found);
                }
            }
        }
        found.sort_by_cached_key(|call| self.show(call));
        found
    }
}

/// Each parameter, by name, as the positional variable `$i` of `waits`.
fn positions<'p>(params: impl Iterator<Item = &'p String>) -> Vec<(String, Type)> {
    params
        .enumerate()
        .map(|(i, p)| (p.clone(), Type::Var(format!("${i}"))))
        .collect()
}

/// The fields of a constructor, with what the variables of its scheme are
/// as parameters of its type; none when its type's arguments are not
/// distinct variables, as for a GADT constructor.
fn fields(scheme: &Type) -> Vec<(Vec<(String, Type)>, &Type)> {
    let (_, _, mut body) = peel_scheme(scheme);
    let (_, args) = built(body).spine();
    let names: Vec<&String> = args
        .iter()
        .filter_map(|a| match a {
            Type::Var(v) => Some(v),
            _ => None,
        })
        .collect();
    if names.len() != args.len() || (1..names.len()).any(|i| names[..i].contains(&names[i])) {
        return Vec::new();
    }
    let subst = positions(names.into_iter());
    let mut out = Vec::new();
    while let Type::Fun { param, result, .. } = body {
        out.push((subst.clone(), &**param));
        body = result;
    }
    out
}

#[cfg(test)]
#[path = "hidden_tests.rs"]
mod tests;
