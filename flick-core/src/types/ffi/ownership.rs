//! Ownership, borrowed-storage, and callback lifetime contract checks for
//! `foreign` declarations (`OWN-12`, `#1283`).

use std::collections::HashSet;

use flick_ir::{ForeignMode, Retention};

use crate::diagnostics::codes;
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::fields::FieldMode;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::literal;
use crate::types::Checker;
use crate::types::classes::ownership::binder_implicit_constraints;
use crate::types::classes::{Dict, Outcome};
use crate::types::lang::{self, Lang};
use crate::types::local_storage::{STATE, slot_parts, state_region};
use crate::types::ty::{Binder, Type};
use crate::types::typing::ForeignInfo;

const MAX_WALK_DEPTH: usize = 32;

impl Checker<'_> {
    /// Decides whether foreign argument `param` is deep-copied across an
    /// untrusted boundary:
    /// - Ordinary Flick data (records, lists, tuples, ADTs, type variables)
    ///   copies via `holds_data` so host mutations cannot alter the original.
    /// - A `Local s R` borrow passes by live reference only when the binding
    ///   explicitly declares `mut s` in its effect row; read-only `Local`
    ///   borrows copy on the boundary so host writes cannot corrupt storage.
    /// - `Owned R` (transferred with `owned i` or reviewed call-borrowed)
    ///   passes without copying via `holds_data == false`.
    pub(super) fn copies_foreign_param(&self, param: &Type, body: &Type) -> bool {
        if let Some(region) = self.local_storage_region(param) {
            return !self.body_declares_mut_region(body, &region);
        }
        self.holds_data(param)
    }

    /// Validates ownership transfer, borrow retention, mutable-record wrappers,
    /// callback cardinality/suspension, pure-minting restrictions, and
    /// `reviewed` audit markers on `foreign` declarations.
    #[allow(clippy::too_many_arguments, clippy::too_many_lines)]
    pub(super) fn check_foreign_ownership(
        &mut self,
        decl: &Node,
        scheme: &Type,
        binders: &[Binder],
        params: &[Type],
        body: &Type,
        info: &ForeignInfo,
        retention: Option<Retention>,
        span: Span,
    ) {
        if lang::module_of(Lang::Dup).is_none() {
            return;
        }
        let trusted = self.is_trusted_foreign_source(decl);
        let givens = self.foreign_ownership_givens(scheme, binders);

        let mut needs_review = false;
        for (i, param) in params.iter().enumerate() {
            let is_owned = info.adapter.owned.contains(&i);
            let is_local = self.mentions_local_storage(param);
            if is_local {
                needs_review = true;
                self.check_local_storage_param(i, param, info.mode, is_owned, retention, span);
            }
            if !trusted && self.contains_unwrapped_storage_record(param) {
                let shown = self.show(param);
                self.error(
                    codes::F002,
                    span,
                    format!(
                        "parameter {i} of type `{shown}` contains a mutable or atomic storage record that cannot cross a foreign boundary directly; pass an immutable snapshot record, borrow `Local s ...` with `retention call` and `reviewed`, or transfer `Owned ...` with `owned {i}` and `reviewed`"
                    ),
                );
            }
            if self.is_callback_param(param) {
                self.check_foreign_callback_param(
                    i, param, info.mode, retention, trusted, is_local, span,
                );
            }
            if !matches!(
                self.check_ownership(param, &givens, Lang::Dup, &mut Vec::new(), 0),
                Outcome::Missing(..)
            ) {
                continue;
            }
            needs_review = true;
            if is_owned {
                continue;
            }
            let is_once = self.once_parts(param).is_some();
            let shown = self.show(param);
            if retention == Some(Retention::Owner) {
                let detail = if is_once {
                    format!(
                        "one-shot parameter {i} of type `{shown}` cannot be retained with `retention owner` without `owned {i}`"
                    )
                } else {
                    format!(
                        "non-duplicable parameter {i} of type `{shown}` cannot be retained with `retention owner` without `owned {i}`"
                    )
                };
                self.error(codes::F002, span, detail);
            } else if retention.is_none() {
                self.error(
                    codes::F002,
                    span,
                    format!(
                        "non-duplicable parameter {i} of type `{shown}` needs `owned {i}` (if consumed) or `retention call` (if borrowed for the call duration)"
                    ),
                );
            } else if info.mode == ForeignMode::Async
                && self
                    .whnf_captured(param)
                    .0
                    .spine()
                    .0
                    .is_lang(Lang::OwnedStorage)
            {
                self.error(
                    codes::F002,
                    span,
                    format!(
                        "borrowed storage parameter {i} of type `{shown}` cannot cross a suspending `Async` foreign call; pass an immutable snapshot or transfer ownership with `owned {i}`"
                    ),
                );
            }
        }

        let result = self.result_of(body);
        if !trusted && self.mentions_local_storage(&result) {
            let shown = self.show(&result);
            self.error(
                codes::F002,
                span,
                format!(
                    "external `foreign` declaration cannot return borrowed local storage `{shown}`; return an immutable snapshot or transfer `Owned` storage"
                ),
            );
        }
        if !trusted && self.contains_unwrapped_storage_record(&result) {
            let shown = self.show(&result);
            self.error(
                codes::F002,
                span,
                format!(
                    "external `foreign` declaration cannot return unwrapped mutable or atomic storage record `{shown}`; return an immutable snapshot record or `Owned` storage"
                ),
            );
        }
        let result_non_dup = matches!(
            self.check_ownership(&result, &givens, Lang::Dup, &mut Vec::new(), 0),
            Outcome::Missing(..)
        );
        if result_non_dup {
            needs_review = true;
            let shown = self.show(&result);
            if info.mode == ForeignMode::Pure && params.is_empty() {
                self.error(
                    codes::F001,
                    span,
                    format!(
                        "a `foreign pure` constant cannot have non-duplicable type `{shown}`; create each owner through an effectful call (`foreign effect` with `->{{}}`)"
                    ),
                );
            } else if info.mode == ForeignMode::Pure && result.spine().0.is_lang(Lang::OwnedStorage)
            {
                self.error(
                    codes::F001,
                    span,
                    format!(
                        "a `foreign pure` function cannot mint mutable `Owned` storage `{shown}`; use `foreign effect` with `->{{}}`"
                    ),
                );
            }
        }

        if needs_review && !trusted && !info.adapter.has_word("reviewed") {
            self.error(
                codes::F002,
                span,
                "external `foreign` declaration involving borrowed (`Local`) or non-duplicable (`linear`, `affine`, `Owned`, or `Once`) storage requires `reviewed \"<fingerprint>\"` to audit host ownership behavior".to_owned(),
            );
        }
    }

    pub(in crate::types) fn foreign_ownership_givens(
        &self,
        scheme: &Type,
        binders: &[Binder],
    ) -> Vec<(Type, Dict)> {
        let mut givens: Vec<(Type, Dict)> = Vec::new();
        let var_tys: Vec<Type> = binders.iter().map(|b| Type::Var(b.name.clone())).collect();
        for c in binder_implicit_constraints(binders, &var_tys) {
            let shown = self.show_exact(&c);
            givens.push((c, Dict::Given(shown)));
        }
        if let Type::Forall { constraints, .. } = scheme {
            for c in constraints {
                let shown = self.show_exact(c);
                givens.push((c.clone(), Dict::Given(shown)));
            }
        }
        givens
    }

    fn check_local_storage_param(
        &mut self,
        index: usize,
        param: &Type,
        mode: ForeignMode,
        is_owned: bool,
        retention: Option<Retention>,
        span: Span,
    ) {
        let shown = self.show(param);
        if retention == Some(Retention::Owner) {
            self.error(
                codes::F002,
                span,
                format!(
                    "borrowed storage parameter {index} of type `{shown}` cannot be retained past the call with `retention owner`; use `retention call`"
                ),
            );
        }
        if is_owned {
            self.error(
                codes::F002,
                span,
                format!(
                    "borrowed storage parameter {index} of type `{shown}` cannot transfer ownership with `owned {index}`; borrow it with `retention call`"
                ),
            );
        }
        if mode == ForeignMode::Async {
            self.error(
                codes::F002,
                span,
                format!(
                    "borrowed storage parameter {index} of type `{shown}` cannot cross a suspending `Async` foreign call; pass an immutable snapshot or transfer `Owned` storage"
                ),
            );
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_foreign_callback_param(
        &mut self,
        index: usize,
        param: &Type,
        mode: ForeignMode,
        retention: Option<Retention>,
        trusted: bool,
        is_local: bool,
        span: Span,
    ) {
        let shown = self.show(param);
        if !trusted && mode != ForeignMode::Effect && self.callback_has_async(param) {
            self.error(
                codes::F002,
                span,
                format!(
                    "callback parameter {index} of type `{shown}` suspends with `Async` and cannot cross a direct foreign call; wrap it with `Js.promise_callback` or use `foreign effect`"
                ),
            );
        }
        if !is_local && retention == Some(Retention::Owner) && self.callback_uses_local_state(param)
        {
            self.error(
                codes::F002,
                span,
                format!(
                    "callback parameter {index} of type `{shown}` uses local storage state and cannot be retained past the call with `retention owner`; use `retention call`"
                ),
            );
        }
    }

    fn is_callback_param(&self, param: &Type) -> bool {
        let inner = self.peel_callback_wrapper(param);
        matches!(inner, Type::Fun { .. })
    }

    fn peel_callback_wrapper(&self, ty: &Type) -> Type {
        let mut cur = self.whnf_captured(ty).0;
        loop {
            if let Some(inner) = self.once_parts(&cur) {
                cur = self.whnf_captured(&inner).0;
            } else if let Some(inner) = self.func_ref_parts(&cur) {
                cur = self.whnf_captured(&inner).0;
            } else if let Type::Forall { body, .. } = cur {
                cur = self.whnf_captured(&body).0;
            } else {
                return cur;
            }
        }
    }

    fn callback_has_async(&self, param: &Type) -> bool {
        let Some(async_label) = lang::label(Lang::Async) else {
            return false;
        };
        let mut cur = self.peel_callback_wrapper(param);
        while let Type::Fun {
            effects, result, ..
        } = cur
        {
            if let Some(e) = effects {
                let norm = self.store.normalize(&e.services);
                if norm
                    .entries
                    .iter()
                    .any(|(label, _)| label.name() == Some(async_label))
                {
                    return true;
                }
            }
            cur = self.peel_callback_wrapper(&result);
        }
        false
    }

    fn callback_uses_local_state(&self, param: &Type) -> bool {
        let mut cur = self.peel_callback_wrapper(param);
        while let Type::Fun {
            effects, result, ..
        } = cur
        {
            if let Some(e) = effects {
                let norm = self.store.normalize(&e.services);
                if norm
                    .entries
                    .iter()
                    .any(|(label, _)| label.name() == Some(STATE))
                {
                    return true;
                }
            }
            cur = self.peel_callback_wrapper(&result);
        }
        false
    }

    fn local_storage_region(&self, ty: &Type) -> Option<Type> {
        let mut cur = self.whnf_captured(ty).0;
        while let Type::Forall { body, .. } = cur {
            cur = self.whnf_captured(&body).0;
        }
        if let Type::App { head, .. } = cur
            && let Type::App {
                head: local,
                arg: region,
            } = head.as_ref()
            && local.is_lang(Lang::LocalStorage)
        {
            return Some(self.store.resolve(region));
        }
        None
    }

    fn body_declares_mut_region(&self, body: &Type, region: &Type) -> bool {
        let target = self.store.resolve(region);
        let mut cur = self.whnf_captured(body).0;
        loop {
            match cur {
                Type::Forall { body, .. } => cur = self.whnf_captured(&body).0,
                Type::Fun {
                    effects, result, ..
                } => {
                    if let Some(e) = effects {
                        let norm = self.store.normalize(&e.services);
                        if norm.entries.iter().any(|(label, ty)| {
                            label.name() == Some(STATE)
                                && state_region(ty).is_some_and(|r| self.store.resolve(r) == target)
                        }) {
                            return true;
                        }
                    }
                    cur = self.whnf_captured(&result).0;
                }
                _ => return false,
            }
        }
    }

    fn mentions_local_storage(&self, ty: &Type) -> bool {
        let mut visited = HashSet::new();
        self.mentions_local_storage_rec(ty, &mut visited, 0)
    }

    fn mentions_local_storage_rec(
        &self,
        ty: &Type,
        visited: &mut HashSet<(String, String)>,
        depth: usize,
    ) -> bool {
        if depth >= MAX_WALK_DEPTH {
            return false;
        }
        let (ty, entered) = self.whnf_captured_stopping_at(ty, visited);
        for id in &entered {
            visited.insert(id.clone());
        }
        let found = match &ty {
            Type::Con { module, name } => lang::is(Lang::LocalStorage, module, name),
            Type::App { head, arg } => {
                self.mentions_local_storage_rec(head, visited, depth + 1)
                    || self.mentions_local_storage_rec(arg, visited, depth + 1)
            }
            Type::Fun { param, result, .. } => {
                self.mentions_local_storage_rec(param, visited, depth + 1)
                    || self.mentions_local_storage_rec(result, visited, depth + 1)
            }
            Type::Tuple(items) => items
                .iter()
                .any(|item| self.mentions_local_storage_rec(item, visited, depth + 1)),
            Type::Record(row) => row
                .entries
                .iter()
                .any(|(_, field)| self.mentions_local_storage_rec(field, visited, depth + 1)),
            Type::Forall { body, .. } | Type::Exists { body, .. } => {
                self.mentions_local_storage_rec(body, visited, depth + 1)
            }
            _ => false,
        };
        for id in &entered {
            visited.remove(id);
        }
        found
    }

    fn contains_unwrapped_storage_record(&self, ty: &Type) -> bool {
        let mut visited = HashSet::new();
        self.contains_unwrapped_storage_record_rec(ty, &mut visited, 0)
    }

    fn contains_unwrapped_storage_record_rec(
        &self,
        ty: &Type,
        visited: &mut HashSet<(String, String)>,
        depth: usize,
    ) -> bool {
        if depth >= MAX_WALK_DEPTH {
            return false;
        }
        let (ty, entered) = self.whnf_captured_stopping_at(ty, visited);
        for id in &entered {
            visited.insert(id.clone());
        }
        let found = match &ty {
            Type::App { head, arg } => {
                let (spine_head, _) = ty.spine();
                if spine_head.is_lang(Lang::LocalStorage) || spine_head.is_lang(Lang::OwnedStorage)
                {
                    false
                } else {
                    self.contains_unwrapped_storage_record_rec(head, visited, depth + 1)
                        || self.contains_unwrapped_storage_record_rec(arg, visited, depth + 1)
                }
            }
            Type::Record(row) => row.entries.iter().any(|(_, field)| {
                let (mode, inner) = slot_parts(field);
                mode != FieldMode::Plain
                    || self.contains_unwrapped_storage_record_rec(inner, visited, depth + 1)
            }),
            Type::Tuple(items) => items
                .iter()
                .any(|item| self.contains_unwrapped_storage_record_rec(item, visited, depth + 1)),
            Type::Fun { param, result, .. } => {
                self.contains_unwrapped_storage_record_rec(param, visited, depth + 1)
                    || self.contains_unwrapped_storage_record_rec(result, visited, depth + 1)
            }
            Type::Forall { body, .. } | Type::Exists { body, .. } => {
                self.contains_unwrapped_storage_record_rec(body, visited, depth + 1)
            }
            _ => false,
        };
        for id in &entered {
            visited.remove(id);
        }
        found
    }

    pub(super) fn is_trusted_foreign_source(&self, decl: &Node) -> bool {
        let Some(source) = decl.nodes().find(|n| n.kind == K::ForeignSource) else {
            return true;
        };
        let strings: Vec<_> = source
            .child_tokens()
            .filter(|t| t.kind == K::String)
            .collect();
        match strings.as_slice() {
            [module, _export] => {
                let from = literal::string_value(module.text(self.text));
                from.starts_with("flick:")
            }
            [module]
                if decl.kind == K::ForeignGroup
                    && !source.child_tokens().any(|t| t.kind == K::Ident) =>
            {
                let from = literal::string_value(module.text(self.text));
                from.starts_with("flick:")
            }
            _ => false,
        }
    }
}
