//! Mutable storage a type reaches, and the rule that an exclusive owner
//! holds no state another binding can alias: each field is `Send`, and none
//! shows such storage.

use std::mem;

use super::{Checker, Lang, Node, Row, Span, Type, codes, is_storage_slot, slot_parts};
use crate::iface::{Entity, Namespace};
use crate::types::ConName;
use crate::types::env::Form;
use crate::types::records::braced_record_entry;
use crate::types::ty::Binder;

/// The storage a reachability query counts.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Reach {
    /// Every mutable or atomic slot, `Local` and `Owned` handles included.
    Any,
    /// Storage other bindings can alias: slots of ordinary records, `Local`
    /// handles and `Ref` cells. A nested `Owned` is moved in, never shared;
    /// a function or `Eff` type shows no state of its own, which `Send`
    /// asks about.
    Shared,
}

impl Checker<'_> {
    pub(in crate::types) fn contains_mutable_storage(&self, ty: &Type) -> bool {
        self.reaches_storage(ty, Reach::Any, &mut Vec::new(), 0)
    }

    /// Why an `Owned` record cannot hold a `field`: other bindings may reach
    /// its state. A type variable is checked where it is instantiated.
    fn shared_reach(&self, field: &Type) -> Option<String> {
        if self.reaches_storage(field, Reach::Shared, &mut Vec::new(), 0) {
            return Some("it reaches mutable storage that other bindings can alias".to_owned());
        }
        self.owner_reach(field)
    }

    /// An `Owned` literal or spread rejects each field of `row` that reaches
    /// shared mutable storage (`FLICK-T117`), whatever value fills it. The
    /// span is the field among `items`, or `fallback` for a copied field.
    pub(super) fn check_exclusive_fields(&mut self, row: &Row, items: &[&Node], fallback: Span) {
        for (label, slot) in &row.entries {
            let field = slot_parts(slot).1;
            let Some(why) = self.shared_reach(field) else {
                continue;
            };
            let name = label.to_string();
            let at = items
                .iter()
                .find(|item| {
                    item.record_field_label()
                        .or_else(|| braced_record_entry(item).map(|(l, _)| l))
                        .is_some_and(|t| t.text(self.text) == name)
                })
                .map_or(fallback, |item| self.span(item));
            self.shared_owned_field(&name, field, &why, at);
        }
    }

    /// Each `Owned` record a written type forms, aliases expanded, must hold
    /// no shared mutable storage: `FLICK-T117` at `span`, once per type.
    pub(in crate::types) fn check_owned_payloads(&mut self, ty: &Type, span: Span) {
        let mut found = Vec::new();
        self.owned_payloads(ty, &|_| true, &mut found, 0);
        for payload in found {
            if self.check_owned_payload(&payload, span) {
                return;
            }
        }
    }

    /// Records each `Owned` payload of a scheme `body` that mentions one of
    /// its binders, checked once the item has fixed what they stand for.
    pub(in crate::types) fn note_owned_forms(
        &mut self,
        body: &Type,
        vars: &[Binder],
        subst: &[(String, Type)],
        span: Span,
    ) {
        let bound = |payload: &Type| {
            payload.contains(
                &mut |t| matches!(t, Type::Var(name) if vars.iter().any(|v| &v.name == name)),
            )
        };
        let mut found = Vec::new();
        self.owned_payloads(body, &bound, &mut found, 0);
        let forms = found
            .iter()
            .map(|payload| (payload.substitute(subst), span));
        self.cx.ownership.owned_forms.extend(forms);
    }

    /// An instantiation that makes an `Owned` payload reach shared mutable
    /// storage is `FLICK-T117` at the use that instantiated it.
    pub(in crate::types) fn settle_owned_forms(&mut self) {
        let mut reported: Vec<Span> = Vec::new();
        for (payload, span) in mem::take(&mut self.cx.ownership.owned_forms) {
            if !reported.contains(&span) && self.check_owned_payload(&self.zonk(&payload), span) {
                reported.push(span);
            }
        }
    }

    fn check_owned_payload(&mut self, payload: &Type, span: Span) -> bool {
        let Type::Record(row) = self.whnf(payload) else {
            return false;
        };
        let shared = row.entries.iter().find_map(|(label, slot)| {
            let field = slot_parts(slot).1;
            let why = self.shared_reach(field)?;
            Some((label.to_string(), field.clone(), why))
        });
        let Some((name, field, why)) = shared else {
            return false;
        };
        self.shared_owned_field(&name, &field, &why, span);
        true
    }

    /// The payload of each `Owned` record that `ty` forms, aliases expanded,
    /// that `keep` selects.
    fn owned_payloads(
        &self,
        ty: &Type,
        keep: &dyn Fn(&Type) -> bool,
        found: &mut Vec<Type>,
        depth: u8,
    ) {
        if depth > 32 {
            return;
        }
        let ty = self.borrowed_head(ty);
        if let Type::App { head, arg } = ty.as_ref()
            && head.is_lang(Lang::OwnedStorage)
            && keep(arg)
        {
            found.push((**arg).clone());
        }
        ty.for_each_child(&mut |child| self.owned_payloads(child, keep, found, depth + 1));
    }

    fn shared_owned_field(&mut self, name: &str, field: &Type, why: &str, at: Span) {
        let shown = self.show(field);
        self.error(
            codes::T117,
            at,
            format!("an `Owned` record cannot hold field `{name}` of type `{shown}`: {why}"),
        );
    }

    fn reaches_storage(
        &self,
        ty: &Type,
        reach: Reach,
        seen: &mut Vec<(ConName, ConName)>,
        depth: u8,
    ) -> bool {
        if depth > 24 {
            return false;
        }
        let ty = self.whnf(ty);
        if is_storage_slot(&ty) {
            return true;
        }
        let (head, _) = ty.spine();
        if head.is_lang(Lang::OwnedStorage) {
            return reach == Reach::Any;
        }
        // a callable's or a computation's type shows no state it holds
        if reach == Reach::Shared && (matches!(ty, Type::Fun { .. }) || head.is_lang(Lang::Eff)) {
            return false;
        }
        if head.is_lang(Lang::LocalStorage) || (reach == Reach::Shared && head.is_lang(Lang::Ref)) {
            return true;
        }
        if let Type::Record(row) = &ty
            && row.entries.iter().any(|(_, field)| is_storage_slot(field))
        {
            return true;
        }
        let mut found = false;
        ty.for_each_child(&mut |child| {
            if !found && self.reaches_storage(child, reach, seen, depth + 1) {
                found = true;
            }
        });
        if found {
            return true;
        }
        if let Type::Con { module, name } = head {
            let key = (*module, *name);
            if seen.contains(&key) {
                return false;
            }
            if let Some(def) = self.env.type_def(module, name)
                && let Form::Adt { constructors, .. } = def.typing()
            {
                seen.push(key);
                for con in constructors {
                    let entity = Entity {
                        module: module.to_string(),
                        namespace: Namespace::Constructor,
                        name: con.clone(),
                    };
                    for field in self.entity_fields(&entity) {
                        if self.reaches_storage(&field, reach, seen, depth + 1) {
                            return true;
                        }
                    }
                }
            }
        }
        false
    }
}
