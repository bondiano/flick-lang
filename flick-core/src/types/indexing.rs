//! Tight indexing (`xs[i]`, `map[k]`) via `Index c k r v` and checked mutable
//! index assignment (`arr[i] = v`, `arr[i] op= v`) via `IndexMut c k r e v` (`#2282`).

use super::Checker;
use super::classes::{Dict, Outcome, WantedSite, args_of};
use super::kinds::Kind;
use super::lang::{self, Lang};
use super::ownership::DiscardReason;
use super::ty::{Effects, Type};
use super::typing::{IndexWorker, Range};
use crate::diagnostics::codes;
use crate::numeric::default_num;
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;

#[cfg(test)]
#[path = "indexing_tests.rs"]
mod tests;

#[cfg(test)]
#[path = "adaptive_indexing_tests.rs"]
mod adaptive_tests;

/// Extracts `(region, element_type)` when `ty` is `Local.Array.Array s a`.
fn local_array_parts(ty: &Type) -> Option<(Type, Type)> {
    let (head, args) = ty.spine();
    if head.is_lang(Lang::LocalArray)
        && let [region, elem] = args[..]
    {
        return Some((region.clone(), elem.clone()));
    }
    None
}

impl Checker<'_> {
    /// Settles deferred `Index` and `IndexMut` constraints before closing rows.
    pub(in crate::types) fn settle_index_constraints(&mut self) {
        if self
            .classes
            .wanted
            .iter()
            .any(|w| matches!(w.site, WantedSite::Index(..) | WantedSite::IndexMut(_)))
        {
            self.solve_classes(false);
            for w in &self.classes.wanted {
                if matches!(w.site, WantedSite::Index(..) | WantedSite::IndexMut(_)) {
                    self.store.lower(&w.constraint);
                }
            }
        }
    }

    /// Type-checks `container[index]`, returning `Option v`.
    #[allow(clippy::too_many_lines)]
    pub(super) fn index_expr(&mut self, node: &Node) -> Type {
        let mut children = node.nodes();
        let Some(container_node) = children.next() else {
            return Type::Error;
        };
        let index_node = children.next();
        let container_ty = self.infer(container_node);
        self.adapt_index_container(&container_ty);
        let input = self.whnf(&container_ty);
        if matches!(input, Type::Error) {
            if let Some(idx) = index_node {
                self.infer(idx);
            }
            return Type::Error;
        }
        self.solve_classes(false);
        let input = self.whnf(&container_ty);
        let span = self.span(node);
        let container_span = self.span(container_node);
        let key = node.range();
        let class = Type::lang(Lang::Index);

        if input
            .spine()
            .0
            .inference_meta_root()
            .is_some_and(|m| !self.store.is_numeric(m))
        {
            let key_ty = self.fresh();
            let services = self.store.fresh_widened_row(&Kind::ServiceRow);
            let tag_id = services.inference_meta_root();
            let elem_ty = self.fresh();
            let constraint = Type::apps(
                class,
                [input, key_ty.clone(), services.clone(), elem_ty.clone()],
            );
            self.want_index(constraint, span, container_span, tag_id);
            if let Some(idx) = index_node {
                self.check(idx, &key_ty);
            }
            let effects = Effects {
                widened_from_pure: tag_id,
                ..Effects::new_in(services, Type::empty_row(), &self.sync_services)
            };
            self.call_effects(&effects, span);
            let option_ty = Type::app(Type::lang(Lang::Option), elem_ty);
            self.note_value(key, &option_ty);
            self.note_type(span, &option_ty);
            return option_ty;
        }

        let givens = self.closure(&self.classes.givens);
        let constraint = self
            .project_constraint(&class, &input, &givens)
            .or_else(|| {
                let canonical = self.canon(&input);
                self.project_constraint(&class, &canonical, &givens)
            });
        let Some(constraint) = constraint else {
            if let Some(idx) = index_node {
                self.infer(idx);
            }
            return self.missing_index(container_span, &container_ty);
        };
        let dict = match self.entail(&constraint, &givens, &mut Vec::new()) {
            Outcome::Solved(Dict::Error) => {
                if let Some(idx) = index_node {
                    self.infer(idx);
                }
                return Type::Error;
            }
            Outcome::Solved(dict) => dict,
            Outcome::Budget(chain) => {
                self.over_budget(&constraint, &chain, span);
                return Type::Error;
            }
            Outcome::Conflict(part, paths, held) => {
                self.conflicting_evidence(&part, &paths, held, span);
                return Type::Error;
            }
            Outcome::Stuck | Outcome::Missing(..) => {
                if let Some(idx) = index_node {
                    self.infer(idx);
                }
                return self.missing_index(container_span, &container_ty);
            }
        };
        let args = args_of(&constraint, Lang::Index).expect("an Index constraint");
        let [_, key_ty, services, elem_ty] = args[..] else {
            unreachable!("Index determines its key, service row and value");
        };
        if let Some(idx) = index_node {
            self.check(idx, key_ty);
        }
        let option_ty = Type::app(Type::lang(Lang::Option), elem_ty.clone());
        let worker_kind = self.index_worker(&dict);
        if let Some(result_ty) = self.note_adaptive_read(
            node,
            container_node,
            index_node,
            &dict,
            &input,
            key_ty,
            elem_ty,
            &option_ty,
            worker_kind,
        ) {
            self.note_value(key, &result_ty);
            self.note_type(span, &result_ty);
            return result_ty;
        }
        let worker = self.record_index_worker(key, &dict, &input, elem_ty);
        let result_ty = match worker {
            Some(IndexWorker::ListGet) => option_ty,
            Some(IndexWorker::LocalArrayGet) => {
                if let Some((region, _)) = local_array_parts(&input) {
                    self.require_local(&region, span);
                    self.typing.sync.insert(key);
                    self.ownership_read_storage_field("index", elem_ty, span);
                    self.retain_storage(&option_ty, Some(&region))
                } else {
                    let effects =
                        Effects::new_in(services.clone(), Type::empty_row(), &self.sync_services);
                    self.call_effects(&effects, span);
                    option_ty
                }
            }
            _ => {
                self.record_dict(span, 0, dict);
                let effects =
                    Effects::new_in(services.clone(), Type::empty_row(), &self.sync_services);
                self.call_effects(&effects, span);
                if let Some((region, _)) = local_array_parts(&input) {
                    self.retain_storage(&option_ty, Some(&region))
                } else {
                    option_ty
                }
            }
        };
        self.note_value(key, &result_ty);
        self.note_type(span, &result_ty);
        result_ty
    }

    /// Type-checks `container[index] = value` and `container[index] op= value`.
    #[allow(clippy::too_many_lines)]
    pub(super) fn write_index(
        &mut self,
        assignment: &Node,
        target: &Node,
        value: Option<&Node>,
        compound: Option<(K, &'static str)>,
    ) {
        let mut children = target.nodes();
        let Some(container_node) = children.next() else {
            return;
        };
        let index_node = children.next();
        let container_ty = self.infer(container_node);
        self.adapt_index_container(&container_ty);
        let input = self.whnf(&container_ty);
        if matches!(input, Type::Error) {
            if let Some(idx) = index_node {
                self.infer(idx);
            }
            if let Some(val) = value {
                self.infer(val);
            }
            return;
        }
        self.solve_classes(false);
        let input = self.whnf(&container_ty);
        let assign_span = self.span(assignment);
        let target_span = self.span(target);
        let container_span = self.span(container_node);
        let target_key = target.range();
        let class = Type::lang(Lang::IndexMut);

        if input
            .spine()
            .0
            .inference_meta_root()
            .is_some_and(|m| !self.store.is_numeric(m))
        {
            let key_ty = self.fresh();
            let services = self.store.fresh_of(&Kind::ServiceRow);
            let errors = self.store.fresh_error_row();
            let elem_ty = self.fresh();
            let constraint = Type::apps(
                class,
                [
                    input,
                    key_ty.clone(),
                    services.clone(),
                    errors.clone(),
                    elem_ty.clone(),
                ],
            );
            self.want_index_mut(constraint, target_span, container_span);
            if let Some(idx) = index_node {
                self.check(idx, &key_ty);
            }
            let effects = Effects::new_in(services, errors, &self.sync_services);
            self.call_effects(&effects, assign_span);
            if let Some((base_op, op_str)) = compound {
                self.note_ir_value(target_key, &elem_ty);
                self.record_compound_operator(assignment, &elem_ty, base_op, op_str);
            }
            self.ownership_discard_type(
                &elem_ty,
                target_span,
                DiscardReason::OverwriteStorageField,
            );
            if let Some(val) = value {
                self.check_value(val, &elem_ty);
            }
            return;
        }

        // Check linear overwrite (`FLICK-T107`) on `Local.Array` before class
        // entailment so an unconsumed linear element reports `FLICK-T107`
        // rather than a generic missing-instance error.
        if let Some((region, elem_ty)) = local_array_parts(&input) {
            let before = self.diagnostics.len();
            self.ownership_discard_type(
                &elem_ty,
                target_span,
                DiscardReason::OverwriteStorageField,
            );
            if self.diagnostics[before..]
                .iter()
                .any(|d| d.code == codes::T107)
            {
                self.require_local(&region, assign_span);
                if let Some(idx) = index_node {
                    self.check(idx, &Type::lang(Lang::Int));
                }
                if let Some(val) = value {
                    self.check_value(val, &elem_ty);
                }
                return;
            }
        }

        let givens = self.closure(&self.classes.givens);
        let constraint = self
            .project_constraint(&class, &input, &givens)
            .or_else(|| {
                let canonical = self.canon(&input);
                self.project_constraint(&class, &canonical, &givens)
            });
        let Some(constraint) = constraint else {
            self.missing_index_mut(container_span, &container_ty);
            if let Some(idx) = index_node {
                self.infer(idx);
            }
            if let Some(val) = value {
                self.infer(val);
            }
            return;
        };
        let dict = match self.entail(&constraint, &givens, &mut Vec::new()) {
            Outcome::Solved(Dict::Error) => {
                if let Some(idx) = index_node {
                    self.infer(idx);
                }
                if let Some(val) = value {
                    self.infer(val);
                }
                return;
            }
            Outcome::Solved(dict) => dict,
            Outcome::Budget(chain) => {
                self.over_budget(&constraint, &chain, assign_span);
                return;
            }
            Outcome::Conflict(part, paths, held) => {
                self.conflicting_evidence(&part, &paths, held, assign_span);
                return;
            }
            Outcome::Stuck | Outcome::Missing(..) => {
                self.missing_index_mut(container_span, &container_ty);
                if let Some(idx) = index_node {
                    self.infer(idx);
                }
                if let Some(val) = value {
                    self.infer(val);
                }
                return;
            }
        };
        let args = args_of(&constraint, Lang::IndexMut).expect("an IndexMut constraint");
        let [_, key_ty, services, errors, elem_ty] = args[..] else {
            unreachable!("IndexMut determines its key, rows and value");
        };
        if let Some(idx) = index_node {
            self.check(idx, key_ty);
        }
        let worker = self.record_index_mut_worker(target_key, &dict, &input, elem_ty);
        if worker.is_none() {
            self.record_dict(target_span, 0, dict);
        }
        let effects = Effects::new_in(services.clone(), errors.clone(), &self.sync_services);
        let region = local_array_parts(&input)
            .map(|(r, _)| r)
            .or_else(|| effects.local_region().cloned());
        self.call_effects(&effects, assign_span);
        if let Some((base_op, op_str)) = compound {
            self.ownership_read_storage_field("index", elem_ty, target_span);
            self.note_ir_value(target_key, elem_ty);
            self.record_compound_operator(assignment, elem_ty, base_op, op_str);
        }
        if local_array_parts(&input).is_none() {
            self.ownership_discard_type(elem_ty, target_span, DiscardReason::OverwriteStorageField);
        }
        if let Some(val) = value {
            let since = self.diagnostics.len();
            let actual = self.check_value(val, elem_ty);
            if self.diagnostics[since..]
                .iter()
                .all(|d| d.code != codes::G002)
            {
                self.check_storage_store(&actual, region.as_ref(), self.span(val));
            }
        }
    }

    pub(in crate::types) fn on_index_wanted_solved(
        &mut self,
        span: Span,
        constraint: &Type,
        dict: &Dict,
        tag_id: Option<u32>,
    ) {
        let Some(args) = args_of(constraint, Lang::Index) else {
            return;
        };
        let [container_ty, _, _, elem_ty] = args[..] else {
            return;
        };
        let key = super::typing::range(span);
        match self.record_index_worker(key, dict, container_ty, elem_ty) {
            Some(IndexWorker::ListGet) => {
                self.typing.pure_dispatched_apps.insert(key);
            }
            Some(IndexWorker::LocalArrayGet) => {
                self.typing.sync.insert(key);
                self.typing.pure_dispatched_apps.insert(key);
            }
            _ => {
                if let Some(id) = tag_id {
                    self.cx.forced_runtime.push(id);
                }
            }
        }
    }

    pub(in crate::types) fn on_index_mut_wanted_solved(
        &mut self,
        span: Span,
        constraint: &Type,
        dict: &Dict,
    ) {
        let Some(args) = args_of(constraint, Lang::IndexMut) else {
            return;
        };
        let [container_ty, _, _, _, elem_ty] = args[..] else {
            return;
        };
        let key = super::typing::range(span);
        let _ = self.record_index_mut_worker(key, dict, container_ty, elem_ty);
    }

    fn record_index_worker(
        &mut self,
        key: Range,
        dict: &Dict,
        container_ty: &Type,
        elem_ty: &Type,
    ) -> Option<IndexWorker> {
        let worker = self.index_worker(dict)?;
        let args = match worker {
            IndexWorker::LocalArrayGet => {
                let container = self.whnf(container_ty);
                let (region, _) = local_array_parts(&container)?;
                vec![(Kind::Region, region), (Kind::Type, elem_ty.clone())]
            }
            _ => vec![(Kind::Type, elem_ty.clone())],
        };
        self.typing.builtin_index.insert(key, worker);
        self.record_type_args(key, args);
        Some(worker)
    }

    fn record_index_mut_worker(
        &mut self,
        key: Range,
        dict: &Dict,
        container_ty: &Type,
        elem_ty: &Type,
    ) -> Option<IndexWorker> {
        let worker = self.index_mut_worker(dict)?;
        let container = self.whnf(container_ty);
        let (region, _) = local_array_parts(&container)?;
        self.typing.builtin_index.insert(key, worker);
        self.record_type_args(
            key,
            vec![(Kind::Region, region), (Kind::Type, elem_ty.clone())],
        );
        Some(worker)
    }

    fn index_worker(&self, dict: &Dict) -> Option<IndexWorker> {
        let Dict::Instance { module, name, .. } = dict else {
            return None;
        };
        let instance = self
            .env
            .instances()
            .find(|i| &i.module == module && &i.name == name)?;
        let args = args_of(&instance.head, Lang::Index)?;
        let (head, _) = args.first()?.spine();
        if head.is_lang(Lang::List) && lang::table().find(Lang::ListItemAt).is_some() {
            Some(IndexWorker::ListGet)
        } else if head.is_lang(Lang::LocalArray)
            && lang::table().find(Lang::LocalArrayGetOption).is_some()
        {
            Some(IndexWorker::LocalArrayGet)
        } else {
            None
        }
    }

    fn index_mut_worker(&self, dict: &Dict) -> Option<IndexWorker> {
        let Dict::Instance { module, name, .. } = dict else {
            return None;
        };
        let instance = self
            .env
            .instances()
            .find(|i| &i.module == module && &i.name == name)?;
        let args = args_of(&instance.head, Lang::IndexMut)?;
        let (head, _) = args.first()?.spine();
        if head.is_lang(Lang::LocalArray)
            && lang::table().find(Lang::LocalArraySet).is_some()
            && lang::table().find(Lang::LocalArrayGet).is_some()
        {
            Some(IndexWorker::LocalArrayMut)
        } else {
            None
        }
    }

    pub(in crate::types) fn missing_index(&mut self, container: Span, ty: &Type) -> Type {
        let ty = self.store.resolve(ty);
        let shown = ty
            .inference_meta_root()
            .filter(|&m| self.store.is_numeric(m))
            .map_or_else(
                || self.show(&ty),
                |m| self.show(&Type::lang(default_num(self.store.is_fractional(m)).lang())),
            );
        self.error(
            codes::C001,
            container,
            format!(
                "no `Index` instance for `{shown}`; indexing `x[i]` requires a container implementing `Index`"
            ),
        );
        Type::Error
    }

    pub(in crate::types) fn missing_index_mut(&mut self, container: Span, ty: &Type) {
        let ty = self.store.resolve(ty);
        let shown = ty
            .inference_meta_root()
            .filter(|&m| self.store.is_numeric(m))
            .map_or_else(
                || self.show(&ty),
                |m| self.show(&Type::lang(default_num(self.store.is_fractional(m)).lang())),
            );
        self.error(
            codes::T069,
            container,
            format!(
                "cannot assign to an index of `{shown}`: index assignment requires a mutable indexed container (`IndexMut`, such as `Local.Array`)"
            ),
        );
    }
}
