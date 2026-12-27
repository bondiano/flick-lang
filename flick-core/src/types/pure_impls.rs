//! Direct-call implementations for effect-polymorphic functions.
//!
//! The checker registers generated implementations, same-name variants
//! and legacy `@pure_impl` helpers before checking calls. Once rows and
//! ownership are known, lowering can call the matching implementation
//! without a stage lift or an `AtOnce` wrapper.

mod arrows;
mod explicit;
mod matching;
mod projection;
#[cfg(test)]
mod tests;

use std::mem;

use super::Checker;
use super::bindings::let_parts;
use super::toplevel::{foreign_name, next_non_attr};
use super::ty::Type;
use super::typing::{PendingPureImpl, Range};
use crate::diagnostics::codes;
use crate::iface::{Entity, Namespace};
use crate::source::Span;
use crate::syntax::attr::attr_parts;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::kinds::Kind;

use arrows::{all_tagged_arrows_pure, peel_fun, tag_pure_impl_arrows};

type RawPureImpls = Vec<(String, Vec<(Range, String)>)>;
type MatchedPureImpl = (usize, String, Type, Vec<(Kind, Type)>);

impl<'a> Checker<'a> {
    /// Collects `@pure_impl helper` attributes attached to top-level value
    /// declarations and validates that each names a signed value in this
    /// module.
    #[allow(clippy::too_many_lines)]
    pub(super) fn collect_pure_impls(&mut self, decls: &[&'a Node]) {
        let text = self.text;
        let mut pending: Vec<((u32, u32), String)> = Vec::new();
        let mut raw: RawPureImpls = Vec::new();
        for (i, decl) in decls.iter().enumerate() {
            match decl.kind {
                K::Attribute => {
                    if let Some(parts) = attr_parts(decl, text)
                        && !parts.namespaced
                        && parts.name == "pure_impl"
                    {
                        let arg = decl
                            .child_tokens()
                            .find(|t| t.start >= parts.name_end && t.kind == K::Ident)
                            .map(|t| t.text(text).to_owned());
                        if let Some(helper) = arg {
                            pending.push((decl.range(), helper));
                        }
                    }
                }
                K::Signature => {
                    if !next_non_attr(decls, i).is_some_and(|next| self.pairs(decl, next)) {
                        pending.clear();
                    }
                }
                K::LetDecl => {
                    if pending.is_empty() {
                        continue;
                    }
                    if let Some(name) = let_parts(decl, text).name {
                        raw.push((name, mem::take(&mut pending)));
                    } else {
                        pending.clear();
                    }
                }
                K::ForeignDecl | K::ForeignEntry => {
                    if pending.is_empty() {
                        continue;
                    }
                    if let Some(name) = foreign_name(decl, text) {
                        raw.push((name.to_owned(), mem::take(&mut pending)));
                    } else {
                        pending.clear();
                    }
                }
                K::ForeignGroup => {
                    pending.clear();
                    let members: Vec<&'a Node> = decl
                        .nodes()
                        .filter(|n| n.kind == K::Members)
                        .flat_map(Node::nodes)
                        .collect();
                    let mut group_pending: Vec<((u32, u32), String)> = Vec::new();
                    for member in members {
                        match member.kind {
                            K::Attribute => {
                                if let Some(parts) = attr_parts(member, text)
                                    && !parts.namespaced
                                    && parts.name == "pure_impl"
                                    && let Some(helper) = member
                                        .child_tokens()
                                        .find(|t| t.start >= parts.name_end && t.kind == K::Ident)
                                        .map(|t| t.text(text).to_owned())
                                {
                                    group_pending.push((member.range(), helper));
                                }
                            }
                            K::ForeignEntry if !group_pending.is_empty() => {
                                if let Some(name) = foreign_name(member, text) {
                                    raw.push((name.to_owned(), mem::take(&mut group_pending)));
                                } else {
                                    group_pending.clear();
                                }
                            }
                            _ => group_pending.clear(),
                        }
                    }
                }
                _ => pending.clear(),
            }
        }
        for (owner, attrs) in raw {
            let mut helpers = Vec::new();
            for (range, helper) in attrs {
                let span = Span::new(self.file, range.0, range.1);
                if helper == owner {
                    self.error(
                        codes::S014,
                        span,
                        format!("`@pure_impl {helper}` cannot point `{owner}` to itself"),
                    );
                    continue;
                }
                let Some(scheme) = self.signed_type(&helper) else {
                    self.error(
                        codes::S014,
                        span,
                        format!(
                            "`@pure_impl {helper}` requires a top-level signed value `{helper}` in this module"
                        ),
                    );
                    continue;
                };
                helpers.push((helper, self.exported(&scheme)));
            }
            if !helpers.is_empty() {
                self.typing.pure_impls.push((owner, helpers));
            }
        }
    }

    /// Looks up `@pure_impl` candidates for a value entity (local or imported).
    fn pure_impl_candidates(&self, entity: &Entity) -> Option<Vec<(String, Type)>> {
        if entity.namespace != Namespace::Value {
            return None;
        }
        let table = if entity.module == self.env.module {
            &self.typing.pure_impls
        } else {
            &self.env.interface(&entity.module)?.pure_impls
        };
        table
            .iter()
            .find(|(name, _)| name == &entity.name)
            .map(|(_, helpers)| helpers.clone())
    }

    /// Records a reference to a value carrying `@pure_impl` candidates and
    /// tags arrows that can collapse to pure with a fresh `widened_from_pure`
    /// ID so callbacks, pipes, compositions, and lifts settle cleanly once
    /// rows and class defaults complete.
    pub(super) fn record_pure_impl_ref(
        &mut self,
        entity: &Entity,
        ref_range: Range,
        ty: &mut Type,
    ) {
        let Some(candidates) = self.pure_impl_candidates(entity) else {
            return;
        };
        let tag_id = self
            .store
            .fresh_widened_row(&Kind::ServiceRow)
            .inference_meta_root()
            .filter(|&id| tag_pure_impl_arrows(ty, &candidates, id));
        let idx = self.typing.pending_pure_impls.len();
        self.typing.pending_pure_impls.push(PendingPureImpl {
            ref_range,
            module: entity.module.clone(),
            candidates,
            instantiated_ty: ty.clone(),
            tag_id,
            steps: Vec::new(),
            givens: self.classes.givens.clone(),
        });
        self.typing.pending_pure_impl_chain.insert(ref_range, idx);
    }

    /// Keep pending callback rows open until the solver can select a helper
    /// (e.g. for a local `Codec.transform`). Other indices on a returned value
    /// may have no row constraints at all and must still generalize.
    pub(super) fn keep_pure_impl_rows(&mut self, since: usize) {
        if since == self.typing.pending_pure_impls.len() {
            return;
        }
        let closing = self.open_row_metas();
        for i in since..self.typing.pending_pure_impls.len() {
            let item = &self.typing.pending_pure_impls[i];
            let ty = self.zonk(&item.instantiated_ty);
            let deep = self.store.deep_metas(&ty);
            for &root in &deep {
                if closing.contains(&root) {
                    self.store.lower(&Type::meta(root));
                }
            }
            let Some(tag) = item.tag_id else { continue };
            let mut rows = arrows::callback_rows(&self.store, &ty, tag, item.steps.len());
            rows.retain(|root| deep.contains(root) && !closing.contains(root));
            if rows.is_empty() {
                continue;
            }
            if self.store.level > 0 {
                // A later use, e.g. decode_result, decides the local codec's
                // one row. All its uses must agree on that row.
                for root in rows {
                    self.store.lower(&Type::meta(root));
                }
            } else {
                // A use in another declaration cannot change the decoder
                // of an already built value. Default rows only when the
                // resulting signature matches a real implementation.
                let subst: Vec<_> = rows.iter().map(|&m| (m, Type::empty_row())).collect();
                let trial = super::generalize::replace_metas(&ty, &subst);
                let givens = item.givens.clone();
                let application = matching::Application::of(item);
                if item.candidates.clone().iter().any(|(_, scheme)| {
                    self.match_pure_scheme(&trial, scheme, &givens, application)
                        .is_some()
                }) {
                    self.cx
                        .widened_rows
                        .extend(rows.into_iter().map(Type::meta));
                }
            }
        }
    }

    /// Propagates a `@pure_impl` reference through parenthesization `(expr)`.
    pub(super) fn propagate_pure_impl_paren(&mut self, inner: Range, outer: Range) {
        if let Some(&idx) = self.typing.pending_pure_impl_chain.get(&inner) {
            self.typing.pending_pure_impl_chain.insert(outer, idx);
        }
    }

    /// Records one application or pipe step on a `@pure_impl` call chain.
    pub(super) fn record_pure_impl_step(
        &mut self,
        callee_range: Range,
        app_range: Range,
        arg_range: Range,
    ) {
        let Some(&idx) = self.typing.pending_pure_impl_chain.get(&callee_range) else {
            return;
        };
        let is_hole_outer = self.cx.hole_apps.contains(&app_range);
        self.typing.pending_pure_impls[idx]
            .steps
            .push((app_range, arg_range, is_hole_outer));
        self.typing.pending_pure_impl_chain.insert(app_range, idx);
    }

    /// Propagates `forced_runtime` symmetrically across `widened_links`.
    fn propagate_forced_runtime(&mut self) {
        if self.typing.widened_links.is_empty() || self.typing.forced_runtime.is_empty() {
            return;
        }
        loop {
            let mut changed = false;
            for &(a, b) in &self.typing.widened_links {
                let fa = self.typing.forced_runtime.contains(&a);
                let fb = self.typing.forced_runtime.contains(&b);
                if fa && !fb {
                    self.typing.forced_runtime.insert(b);
                    changed = true;
                } else if fb && !fa {
                    self.typing.forced_runtime.insert(a);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }

    /// Returns true if `widened_from_pure` id `id` (or any id linked to it via
    /// `widened_links`) is forced to runtime either directly or by any pending
    /// call range not yet dispatched to a `@pure_impl`.
    pub(super) fn is_forced_runtime_dyn(&self, id: u32) -> bool {
        let mut component = vec![id];
        let mut cursor = 0;
        while cursor < component.len() {
            let cur = component[cursor];
            cursor += 1;
            if self.is_forced_runtime(cur) {
                return true;
            }
            if self
                .typing
                .pending_forced_runtime
                .iter()
                .any(|(pid, calls)| {
                    *pid == cur
                        && calls
                            .iter()
                            .any(|r| !self.typing.pure_dispatched_apps.contains(r))
                })
            {
                return true;
            }
            for &(a, b) in &self.typing.widened_links {
                if a == cur && !component.contains(&b) {
                    component.push(b);
                } else if b == cur && !component.contains(&a) {
                    component.push(a);
                }
            }
        }
        false
    }

    /// Settles all pending `@pure_impl` references to a fixed point after
    /// `close_rows` + `solve_classes(true)` and before `settle_widened` drains
    /// `pending_widened_*` and `pending_lifts`.
    pub(in crate::types) fn settle_pure_impls(&mut self) {
        self.propagate_forced_runtime();
        if self.typing.pending_pure_impls.is_empty() {
            self.flush_pending_forced_runtime();
            self.propagate_forced_runtime();
            return;
        }
        let pending = mem::take(&mut self.typing.pending_pure_impls);
        self.typing.pending_pure_impl_chain.clear();
        let mut matched: Vec<Option<usize>> = vec![None; pending.len()];
        loop {
            let mut progress = false;
            for (i, item) in pending.iter().enumerate() {
                if matched[i].is_some() {
                    continue;
                }
                let Some((cand_idx, helper, pure_ty, layout_args)) = self.try_match_pure_impl(item)
                else {
                    continue;
                };
                matched[i] = Some(cand_idx);
                progress = true;
                self.apply_pure_impl_dispatch(item, helper, pure_ty, layout_args);
            }
            if !progress {
                break;
            }
        }
        self.flush_pending_forced_runtime();
        for (i, item) in pending.iter().enumerate() {
            let Some(tag_id) = item.tag_id else {
                continue;
            };
            let pure_ok = matched[i].is_some_and(|cand_idx| {
                all_tagged_arrows_pure(&item.instantiated_ty, &item.candidates[cand_idx].1, tag_id)
            });
            if pure_ok {
                self.typing.pure_dispatched_tags.insert(tag_id);
            } else {
                self.typing.forced_runtime.insert(tag_id);
            }
        }
        self.propagate_forced_runtime();
    }

    fn flush_pending_forced_runtime(&mut self) {
        let pending = mem::take(&mut self.typing.pending_forced_runtime);
        for (id, calls) in pending {
            if calls
                .iter()
                .any(|r| !self.typing.pure_dispatched_apps.contains(r))
            {
                self.typing.forced_runtime.insert(id);
            } else if !calls.is_empty() && !self.is_forced_runtime(id) {
                self.typing.pure_dispatched_tags.insert(id);
            }
        }
    }

    fn try_match_pure_impl(&mut self, item: &PendingPureImpl) -> Option<MatchedPureImpl> {
        let actual = self.zonk(&item.instantiated_ty);
        let application = matching::Application::of(item);
        for (cand_idx, (helper, scheme)) in item.candidates.iter().enumerate() {
            if let Some((pure_ty, layout_args)) =
                self.match_pure_scheme(&actual, scheme, &item.givens, application)
            {
                return Some((cand_idx, helper.clone(), pure_ty, layout_args));
            }
        }
        None
    }

    #[cfg_attr(target_arch = "wasm32", allow(clippy::needless_pass_by_value))]
    fn apply_pure_impl_dispatch(
        &mut self,
        item: &PendingPureImpl,
        helper: String,
        pure_ty: Type,
        layout_args: Vec<(Kind, Type)>,
    ) {
        self.typing
            .pure_impl_dispatch
            .insert(item.ref_range, (item.module.clone(), helper));
        self.replace_pending_type(item.ref_range, &pure_ty);
        #[cfg(not(target_arch = "wasm32"))]
        {
            self.typing
                .pending_type_args
                .retain(|(at, _)| *at != item.ref_range);
            self.typing
                .pending_type_args
                .push((item.ref_range, layout_args));
        }
        #[cfg(target_arch = "wasm32")]
        let _ = layout_args;
        for (at, actual, _, _) in &mut self.typing.pending_lifts {
            if *at == item.ref_range {
                *actual = pure_ty.clone();
            }
        }
        let mut cur = pure_ty;
        for &(app_range, arg_range, is_hole_outer) in &item.steps {
            let Some((param, effects, result)) = peel_fun(&cur) else {
                break;
            };
            if !is_hole_outer {
                self.replace_pending_type(app_range, &result);
            }
            for (at, actual, expected, hole_body) in &mut self.typing.pending_lifts {
                if *at == arg_range && !*hole_body {
                    *expected = param.clone();
                }
                if *at == app_range && *hole_body == is_hole_outer {
                    *actual = result.clone();
                }
            }
            if effects.is_none() {
                self.typing.runtime.remove(&app_range);
                self.typing.sync.remove(&app_range);
                self.typing.pure_dispatched_apps.insert(app_range);
            }
            cur = result;
        }
    }

    #[cfg_attr(
        all(target_arch = "wasm32", not(feature = "ide")),
        allow(clippy::unused_self)
    )]
    fn replace_pending_type(&mut self, at: Range, ty: &Type) {
        #[cfg(not(target_arch = "wasm32"))]
        {
            self.typing.pending_ir_values.retain(|(r, _)| *r != at);
            self.typing.pending_ir_values.push((at, ty.clone()));
        }
        #[cfg(feature = "ide")]
        {
            self.typing.pending_types.retain(|(r, _)| *r != at);
            self.typing.pending_types.push((at, ty.clone()));
        }
        #[cfg(all(target_arch = "wasm32", not(feature = "ide")))]
        let _ = (at, ty);
    }
}

/// In `(b -> a ->{r; e} b)^c` the runtime stage also carries `^c`.
/// The corresponding pure callback carries it only on the outer arrow.
/// Compare those spellings alike, retaining any independent inner bound.
pub(in crate::types) fn collapse_repeated_capture(ty: &mut Type) {
    let Type::Captured {
        ty,
        captures,
        value: false,
        ..
    } = ty
    else {
        return;
    };
    let mut arrow = ty.as_mut();
    while let Type::Fun {
        effects: None,
        result,
        ..
    } = arrow
    {
        if let Type::Captured {
            ty,
            captures: nested,
            value: false,
            ..
        } = result.as_ref()
            && nested == captures
            && ty.is_pure_arrow()
        {
            *result = ty.clone();
        }
        arrow = result;
    }
}
