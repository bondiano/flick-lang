//! An `Owned` record holds no state another binding can alias: no field of
//! its payload reaches a slot of an ordinary record, a `Local` handle or a
//! `Ref`, and each is `Send` but for what its type variables stand for: code
//! under any qualifier but `^{}` is not, nor is a type whose module publishes
//! no `Send` (`capabilities.rs`). A nested `Owned` is moved in, never shared.
//! The rule holds where a record is allocated as `Owned`, where a written type names one, and
//! where instantiating a scheme fixes the payload of one.

use std::collections::HashMap;
use std::mem;

use super::{Check, Checker, Inst, error, substitute};
use crate::syntax::{Name, Path};
use crate::types::{Fields, Scheme, Type};
use crate::variance::occurs;

pub(super) fn owned() -> Path {
    Path::new("Prelude", "Owned")
}

/// The payload of each `Owned` record that `t` names.
fn owned_payloads(t: &Type, out: &mut Vec<Type>) {
    match t {
        Type::App(head, payload) if matches!(&**head, Type::Con(p) if *p == owned()) => {
            owned_payloads(payload, out);
            out.push((**payload).clone());
        }
        Type::App(a, b) | Type::Fun(a, _, b) => {
            owned_payloads(a, out);
            owned_payloads(b, out);
        }
        Type::Bounded(x, _) | Type::Captured(x, _) | Type::Eff(_, _, x) | Type::Ref(x) => {
            owned_payloads(x, out);
        }
        Type::Tuple(ts) | Type::Dict(_, ts) => {
            for t in ts.iter() {
                owned_payloads(t, out);
            }
        }
        Type::Record(Fields { fields, .. }) => {
            for t in fields.values() {
                owned_payloads(t, out);
            }
        }
        Type::Exists(_, _, b) | Type::OpenedExists(_, _, b) => owned_payloads(b, out),
        Type::Forall(s) => owned_payloads(&s.body, out),
        _ => {}
    }
}

/// A slot of a record: `Mutable` or `Atomic` when it can be written, and its
/// field type.
pub(super) fn slot(t: &Type) -> (Option<&str>, &Type) {
    match t {
        Type::App(head, value)
            if let Type::Con(p) = &**head
                && &*p.module == "$storage" =>
        {
            (Some(&*p.name), value)
        }
        _ => (None, t),
    }
}

impl Checker<'_> {
    /// An `Owned` allocation or written type whose payload `record` holds
    /// shared mutable storage is rejected.
    pub(super) fn exclusive_payload(&self, record: &Type) -> Check<()> {
        let Type::Record(fields) = self.resolve(record) else {
            return Ok(());
        };
        for (name, value) in &self.zonk_fields(&fields).fields {
            let field = slot(value).1;
            if self.reaches_shared(field, &mut Vec::new()) || !self.reach_holds(field, false) {
                return error(
                    "Owned",
                    format!("field `{name}` reaches mutable storage other bindings can alias"),
                );
            }
        }
        Ok(())
    }

    /// Each `Owned` record a written type names holds no shared storage.
    pub(super) fn exclusive_written(&self, t: &Type) -> Check<()> {
        let mut payloads = Vec::new();
        owned_payloads(t, &mut payloads);
        payloads.iter().try_for_each(|p| self.exclusive_payload(p))
    }

    /// Records each `Owned` payload of `s` over one of its variables, as the
    /// instance `map` fixes it, for [`Self::settle_owned_forms`].
    pub(super) fn note_owned_forms(&mut self, s: &Scheme, map: &HashMap<Name, Inst>) {
        let mut payloads = Vec::new();
        owned_payloads(&s.body, &mut payloads);
        let over_vars = |p: &Type| s.vars.iter().any(|(v, _)| occurs(v, p));
        let forms = payloads
            .iter()
            .filter(|p| over_vars(p))
            .map(|p| substitute(p, map));
        self.owned_forms.extend(forms);
    }

    /// The instances of `Owned` payloads, once their metas are solved.
    pub(super) fn settle_owned_forms(&mut self) -> Check<()> {
        for payload in mem::take(&mut self.owned_forms) {
            self.exclusive_payload(&self.zonk(&payload))?;
        }
        Ok(())
    }

    /// Whether a value of `t` reaches state other bindings can alias. A
    /// callable's or a computation's type shows no state it holds, which
    /// `Send` asks about.
    fn reaches_shared(&self, t: &Type, seen: &mut Vec<Path>) -> bool {
        match self.follow(t) {
            Type::Ref(_) => true,
            Type::Bounded(t, _) | Type::Captured(t, _) => self.reaches_shared(&t, seen),
            Type::Forall(s) => self.reaches_shared(&s.body, seen),
            Type::Exists(_, _, b) | Type::OpenedExists(_, _, b) => self.reaches_shared(&b, seen),
            Type::Tuple(ts) => ts.iter().any(|t| self.reaches_shared(t, seen)),
            Type::Record(f) => (self.zonk_fields(&f).fields.values())
                .any(|t| slot(t).0.is_some() || self.reaches_shared(t, seen)),
            t @ (Type::Con(_) | Type::App(..)) => {
                let mut args = Vec::new();
                let mut head = t;
                while let Type::App(h, a) = head {
                    args.push((*a).clone());
                    head = self.resolve(&h);
                }
                args.reverse();
                let Type::Con(p) = head else { return false };
                if p == owned() {
                    return false;
                }
                if p == Path::new("Prelude", "Local") || p.module.as_ref() == "$storage" {
                    return true;
                }
                if args.iter().any(|t| self.reaches_shared(t, seen)) {
                    return true;
                }
                if seen.contains(&p) {
                    return false;
                }
                seen.push(p.clone());
                self.fields_of(&p, &args)
                    .is_some_and(|fields| fields.iter().any(|t| self.reaches_shared(t, seen)))
            }
            _ => false,
        }
    }
}
