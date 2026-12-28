//! Expressions, checked bidirectionally: [`Checker::check`] pushes an expected
//! type into lambdas, branches and literals, so a higher-rank parameter type
//! from a signature reaches the callback that must satisfy it; [`Checker::infer`] synthesizes a type otherwise.

use crate::types::ParamName;
use std::mem;

use super::Checker;
use super::convert::is_type;
use super::local_storage::RegionName;
use super::regions::Held;
use super::stub::StubHint;
use super::ty::Type;
use super::typing::Ref;
use crate::diagnostics::codes;
use crate::numeric;
use crate::source;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::literal::split_number_suffix;
use crate::syntax::sugar::{on_projection_section, on_use_application};
use crate::types::lang::Lang;

mod matching;

/// The body of a function the checker types, given the type of its first
/// parameter and the result its stages leave, if known; called once.
/// The parameter type and arrow effects of each stage of a function.
pub type Stages = [(Type, Option<Box<super::ty::Effects>>)];

pub type Body<'b, 'c> = dyn FnMut(&mut Checker<'c>, &Stages, Option<Type>) -> Type + 'b;

/// What [`Checker::function_typed`] keeps across the call of a body.
struct OpenFunction {
    saved: bool,
    perf_mark: usize,
    owner_mark: usize,
    mark: usize,
    givens: usize,
    uses: usize,
    rest: Option<Type>,
    stages: Vec<(Type, Option<Box<super::ty::Effects>>)>,
    closures: Vec<(usize, Option<Type>)>,
    unknown: Option<(usize, Type)>,
    level: u32,
    inferred: bool,
    inferred_result: bool,
    returns: Type,
    outer: super::effects::Stage,
}

impl<'c> Checker<'c> {
    pub fn check(&mut self, node: &Node, expected: &Type) {
        let outer = self.cx.index.at.replace(self.span(node));
        self.check_value(node, expected);
        self.cx.index.at = outer;
    }

    /// Whether `node` names a top-level value, a constructor or an operation,
    /// which close over no local.
    fn names_top_level(&self, node: &Node) -> bool {
        let mut node = node;
        while node.kind == K::ParenExpr {
            let Some(inner) = node.nodes().next() else {
                return false;
            };
            node = inner;
        }
        node.kind == K::NameExpr
            && matches!(
                self.typing.names.get(&node.range()),
                Some(Ref::Value { .. } | Ref::Constructor(_) | Ref::Operation { .. })
            )
    }

    /// Whether `node` names a value declared as a `Once`.
    fn names_once(&self, node: &Node) -> bool {
        let declared = match self.known_type(node).map(|t| self.whnf(&t)) {
            Some(Type::Forall { body, .. }) => Some(*body),
            declared => declared,
        };
        declared.is_some_and(|t| self.once_parts(&t).is_some())
    }

    pub(super) fn check_value(&mut self, node: &Node, expected: &Type) -> Type {
        if node.kind == K::ProjectionExpr {
            return on_projection_section(node, |section| self.check_value(section, expected));
        }
        if node.kind == K::UseStmt {
            return on_use_application(node, |app| self.check_value(app, expected));
        }
        let (target, captures) = self.whnf_captured(expected);
        if let Type::Forall { .. } = target {
            return self.check_forall(node, expected, &target, captures);
        }
        if self.expects_func_ref(node, &target) {
            return self.check_func_ref(node, &target, expected);
        }
        if let Some(result) = self.check_once_expected(node, &target, expected) {
            return result;
        }
        let actual_type = match node.kind {
            K::ParenExpr => {
                let borrow_cb = self.cx.regions.pending_borrow.is_some();
                let child = node
                    .nodes()
                    .next()
                    .expect("parenthesized expression has inner node");
                let inner = self.check_value(child, expected);
                self.propagate_pure_impl_paren(child.range(), node.range());
                if borrow_cb {
                    self.note_head(node, &inner);
                    return self.storage_value(node, inner);
                }
                Some(inner)
            }
            K::Block => Some(self.block(node, Some(expected))),
            K::FunExpr => {
                let actual = self.lambda(node, Some(expected));
                Some(self.retain_storage(expected, [&actual]))
            }
            K::BinExpr if !super::pipes::composes(node) && !node.has_token(K::OrElse) => {
                Some(self.check_inferred(node, expected))
            }
            K::Literal | K::NameExpr | K::UnitExpr => {
                let actual = self.infer(node);
                self.expect_storage_value(&actual, expected, self.span(node));
                Some(actual)
            }
            _ => self.check_compound_value(node, &target, captures, expected),
        };
        self.note_head(node, expected);
        self.storage_value(node, actual_type.unwrap_or_else(|| expected.clone()))
    }

    // check_value recurses once per nesting level, so its rarer shapes live
    // apart: their locals would otherwise widen every level's stack frame

    #[cfg_attr(target_arch = "wasm32", inline)]
    #[cfg_attr(not(target_arch = "wasm32"), inline(never))]
    fn check_once_expected(&mut self, node: &Node, target: &Type, expected: &Type) -> Option<Type> {
        if matches!(
            node.kind,
            K::Block | K::IfExpr | K::MatchExpr | K::ParenExpr
        ) {
            return None;
        }
        let named = node.kind == K::NameExpr;
        let eligible = named
            || matches!(
                node.kind,
                K::FunExpr
                    | K::ClauseFunExpr
                    | K::SectionExpr
                    | K::OperatorSection
                    | K::AccessorExpr
                    | K::TaskExpr
                    | K::LazyExpr
            )
            || (node.kind == K::AppExpr && super::holes::has_hole(node));
        if !eligible {
            return None;
        }
        let fn_ty = self.once_parts(target)?;
        // a name fits `Once` as any function does, but a `forall` inside it
        // only when checked against it; a `Once` value is passed on as it is
        if named
            && (!matches!(self.whnf_captured(&fn_ty).0, Type::Forall { .. })
                || self.names_once(node))
        {
            return None;
        }
        let borrow_cb = self.cx.regions.pending_borrow.is_some();
        let prev = mem::replace(&mut self.cx.ownership.expecting_once, true);
        let inner = self.check_value(node, &fn_ty);
        self.cx.ownership.expecting_once = prev;
        Some(if borrow_cb { inner } else { expected.clone() })
    }

    #[cfg_attr(target_arch = "wasm32", inline)]
    #[cfg_attr(not(target_arch = "wasm32"), inline(never))]
    fn check_compound_value(
        &mut self,
        node: &Node,
        target: &Type,
        captures: Option<Type>,
        expected: &Type,
    ) -> Option<Type> {
        let children: Vec<&Node> = node.nodes().collect();
        match (node.kind, target) {
            (K::ClauseFunExpr, _) => {
                let actual = self.clause_function(node, Some(expected));
                Some(self.retain_storage(expected, [&actual]))
            }
            (K::AppExpr, _) if super::holes::has_hole(node) => {
                self.apply_hole(node, Some(expected));
                None
            }
            (K::SectionExpr, _) => {
                self.section(node, Some(expected));
                None
            }
            (K::OperatorSection, _) => {
                self.operator_section(node, Some(expected));
                None
            }
            (K::BinExpr, _) if super::pipes::composes(node) => {
                self.compose(node, Some(expected));
                None
            }
            (K::AccessorExpr, _) => {
                self.accessor(node, Some(expected));
                None
            }
            (K::BinExpr, _) if node.has_token(K::OrElse) => {
                self.orelse(node, &children, Some(expected));
                None
            }
            (K::LoopExpr | K::WhileExpr, _) => {
                self.control_loop(node, Some(expected));
                None
            }
            (K::IfExpr, _) => {
                self.if_expr(node, expected);
                None
            }
            (K::MatchExpr, _) => {
                self.match_expr(node, Some(expected));
                None
            }
            (K::TryExpr, _) => {
                self.try_expr(node, Some(expected));
                None
            }
            (K::ResultExpr, _) => Some(self.result_expr(node, Some(expected))),
            (K::CatchExpr, _) => {
                self.catch_expr(node, Some(expected));
                None
            }
            (K::ProvideExpr, _) => {
                self.provide(node, Some(expected));
                None
            }
            (K::MutExpr, _) => Some(self.mut_block(node, Some(expected))),
            (K::ScopeExpr, _) => {
                self.scope_expr(node, Some(expected));
                None
            }
            (K::TupleExpr, Type::Tuple(items)) if items.len() == children.len() => {
                self.check_tuple(node, &children, items, expected);
                None
            }
            (K::ListExpr | K::ForExpr, _) => {
                self.check_collection(node, children, expected, captures)
            }
            (K::RecordExpr, _) if self.check_storage_literal(node, target) => None,
            (K::RecordExpr, Type::Record(row)) => Some(self.check_record(node, row, expected)),
            (K::DoExpr, _) => {
                self.do_expr(node, Some(expected));
                None
            }
            (K::TaskExpr, _) => Some(self.check_task(node, target, expected)),
            (K::LazyExpr, _) => Some(self.check_lazy(node, target, expected)),
            _ => Some(self.check_inferred(node, expected)),
        }
    }

    fn check_inferred(&mut self, node: &Node, expected: &Type) -> Type {
        let fresh = self.store.next_meta_id();
        let since = self.diagnostics.len();
        let actual = self.infer_with_hint(node, &StubHint::direct(Some(expected)));
        if !self.expect_storage_value(&actual, expected, self.span(node))
            && matches!(node.kind, K::AppExpr | K::BinExpr)
        {
            self.explain_callback_return(node, &actual, expected, fresh, since);
        }
        actual
    }

    /// [`Self::check_value`] against a `forall`: the body against its skolems.
    fn check_forall(
        &mut self,
        node: &Node,
        expected: &Type,
        target: &Type,
        captures: Option<Type>,
    ) -> Type {
        self.store.level += 1;
        let mark = self.classes.givens.len();
        let (body, skolems, givens) = self.skolemize(target);
        self.note_leases(&skolems, &body);
        let is_borrow = self.cx.regions.pending_borrow.is_some();
        if let Some((call_range, region_name, exclusive)) = self.cx.regions.pending_borrow.take() {
            if let Some((_, Type::Skolem(id))) = skolems.first() {
                self.typing.borrow_regions.insert(*id, region_name.clone());
                self.open_loan(*id, &region_name);
            }
            self.typing
                .storage_borrows
                .insert(call_range, (region_name, exclusive));
        }
        let hidden = self.hidden_qualifier(expected);
        let body = match hidden {
            Some(hidden) => Self::qualify_hidden(body, hidden),
            None => body,
        };
        let body = match captures {
            Some(captures) if matches!(self.bound_head(expected), Type::Bounded { .. }) => {
                Type::Bounded {
                    ty: Box::new(body),
                    captures: Box::new(captures),
                }
            }
            _ => body,
        };
        self.record_givens(self.span(node), &givens);
        self.classes.givens.extend(givens);
        let saved = mem::take(&mut self.cx.runtime);
        let perf_mark = self.cx.performed.len();
        let (before, held) = (self.cx.regions.holds.len(), self.cx.regions.held.len());
        self.check(node, &body);
        if self.names_top_level(node) {
            // a top-level value has no environment: the regions its
            // instantiated type names under the `forall` it does not hold
            let mut holds = self.cx.regions.holds.split_off(before);
            if skolems.iter().any(|(_, region)| self.is_lease(region)) {
                // a lease shows only in what the parameter takes, so the
                // parameter has to admit it
                let value = self.capture_identity(&body);
                holds.retain(|h| {
                    (h.expected.as_ref()).is_some_and(|t| self.capture_identity(t) != value)
                });
                self.cx.regions.holds.extend(holds);
            }
            self.cx.regions.held.truncate(held);
        }
        let raw_runtime = mem::replace(&mut self.cx.runtime, saved);
        self.cx.runtime |= raw_runtime;
        let performed = self.cx.performed[perf_mark..].to_vec();
        let runtime = self.has_impure_effects(&performed);
        self.classes.givens.truncate(mark);
        self.store.level -= 1;
        let span = self.span(node);
        self.polymorphic_runtime(None, target, runtime, span);
        if !runtime {
            self.polymorphic_cell(None, target, span);
        }
        if is_borrow { body } else { expected.clone() }
    }

    /// A tuple literal against a tuple type of its length.
    pub(super) fn check_tuple(
        &mut self,
        node: &Node,
        children: &[&Node],
        items: &[Type],
        expected: &Type,
    ) {
        let captures = self.whnf_captured(expected).1;
        let mut held = Vec::new();
        for (child, item) in children.iter().zip(items) {
            let item = captures
                .as_ref()
                .map_or_else(|| item.clone(), |c| self.data_field(item, c));
            let actual = self.check_value(child, &item);
            if captures.is_some() {
                held.push((None, actual));
            }
        }
        if let Some(bound) = captures {
            self.hold(super::regions::Hold {
                held,
                visible: super::regions::Visible::Now(Vec::new()),
                bound,
                expected: Some(expected.clone()),
                written: false,
                what: "value",
                span: self.span(node),
            });
        }
    }

    /// A list, a range, a comprehension or a `for` against `expected`; the
    /// type it was inferred with when nothing more specific applies.
    fn check_collection(
        &mut self,
        node: &Node,
        children: Vec<&Node>,
        expected: &Type,
        captures: Option<Type>,
    ) -> Option<Type> {
        let checked = match node.kind {
            K::ListExpr if let Some(range) = super::range_list(node) => {
                self.range_expr(range, true)
            }
            K::ListExpr if let Some(strict) = super::comprehension(node) => {
                self.for_expr(strict, true, Some(expected))
            }
            K::ForExpr => self.for_expr(node, false, Some(expected)),
            _ => {
                if let Some(item) = self.list_item(expected) {
                    self.check_items(node, children, &item, captures, expected);
                    return None;
                }
                let actual = self.infer(node);
                self.expect(&actual, expected, self.span(node));
                return Some(actual);
            }
        };
        self.expect(&checked, expected, self.span(node));
        None
    }

    /// A `task` against `expected`, or the type it was inferred with when
    /// `expected` is not an `Eff`.
    fn check_task(&mut self, node: &Node, target: &Type, expected: &Type) -> Type {
        if self.eff_parts(target).is_some() {
            let actual = self.task(node, Some(expected));
            return self.retain_storage(expected, [&actual]);
        }
        let actual = self.infer(node);
        self.expect(&actual, expected, self.span(node));
        actual
    }

    /// A `lazy` against `expected`, or the type it was inferred with when
    /// `expected` is not a `Lazy`.
    fn check_lazy(&mut self, node: &Node, target: &Type, expected: &Type) -> Type {
        if self.lazy_parts(target).is_some() {
            let actual = self.lazy_expr(node, Some(expected));
            return self.retain_storage(expected, [&actual]);
        }
        let actual = self.infer(node);
        self.expect(&actual, expected, self.span(node));
        actual
    }

    /// A list literal against a list type of `item`s.
    fn check_items(
        &mut self,
        node: &Node,
        children: Vec<&Node>,
        item: &Type,
        captures: Option<Type>,
        expected: &Type,
    ) {
        let mut held = Vec::new();
        for child in children {
            let actual = self.check_value(child, item);
            if captures.is_some() {
                held.push((None, actual));
            }
        }
        if let Some(bound) = captures {
            self.hold(super::regions::Hold {
                held,
                visible: super::regions::Visible::Now(Vec::new()),
                bound,
                expected: Some(expected.clone()),
                written: false,
                what: "value",
                span: self.span(node),
            });
        }
    }

    /// A record literal against a record type.
    pub(super) fn check_record(
        &mut self,
        node: &Node,
        row: &super::ty::Row,
        expected: &Type,
    ) -> Type {
        let row = self.store.zonk_row(row);
        let actual = if let Some(captures) = self.whnf_captured(expected).1 {
            let hidden = self.hidden_qualifier(expected);
            let checked_row = super::ty::Row {
                entries: row
                    .entries
                    .iter()
                    .map(|(n, t)| {
                        let field = if let Some(ref hidden) = hidden
                            && self.is_callable(t)
                            && !matches!(
                                self.qualified_head(t),
                                Type::Captured { .. } | Type::Bounded { .. }
                            ) {
                            self.place_qualifiers(&Self::qualify_hidden(t.clone(), hidden.clone()))
                        } else {
                            self.data_field(t, &captures)
                        };
                        (n.clone(), field)
                    })
                    .collect(),
                tail: row.tail.clone(),
                optional: row.optional.clone(),
                ..super::ty::Row::default()
            };
            // each field holds within the bound where it is checked; the
            // literal is compared with those fields, as the value's own
            // record shows its fields bare
            let actual = self.record(node, Some(&checked_row));
            self.expect(&actual, &Type::Record(checked_row), self.span(node));
            actual
        } else {
            let actual = self.record(node, Some(&row));
            self.expect(&actual, expected, self.span(node));
            actual
        };
        #[cfg(feature = "ide")]
        self.note_literal(node, expected);
        self.retain_storage(expected, [&actual])
    }

    /// The body of a polymorphic type with rigid variables, its class
    /// constraints assumed until the caller drops them.
    fn assume(&mut self, t: &Type) -> Type {
        let (body, _, givens) = self.skolemize(t);
        self.classes.givens.extend(givens);
        body
    }

    pub fn infer(&mut self, node: &Node) -> Type {
        self.infer_with_hint(node, &StubHint::direct(None))
    }

    /// The expected result is for a missing function's definition only. The
    /// application still synthesizes its own type before the comparison.
    pub(super) fn infer_with_hint(&mut self, node: &Node, hint: &StubHint<'_>) -> Type {
        let outer = self.cx.index.at.replace(self.span(node));
        let ty = self.infer_here(node, hint);
        self.cx.index.at = outer;
        ty
    }

    fn infer_here(&mut self, node: &Node, hint: &StubHint<'_>) -> Type {
        if node.kind == K::ProjectionExpr {
            return on_projection_section(node, |section| self.infer(section));
        }
        // `use p <- e` and the rest of its block are `e (fun p -> rest)`
        if node.kind == K::UseStmt {
            return on_use_application(node, |app| self.infer(app));
        }
        // Each right-nested application checks its argument before returning.
        // Keep the other expression kinds' temporaries off that stack.
        let ty = if node.kind == K::BinExpr {
            self.binary(node, hint.result)
        } else {
            self.synthesize(node, hint)
        };
        self.note_head(node, &ty);
        self.storage_value(node, ty)
    }

    fn synthesize(&mut self, node: &Node, hint: &StubHint<'_>) -> Type {
        let children: Vec<&Node> = node.nodes().collect();
        match node.kind {
            K::Literal => match node.child_tokens().next() {
                Some(t) if t.kind == K::Number => self.number(node, t.text(self.text)),
                token => literal_type(token.map(|t| t.kind)),
            },
            K::NameExpr => self.name(node),
            K::AssignStmt => self.assign(node),
            K::DeferStmt => self.defer_stmt(node),
            K::LoopExpr | K::WhileExpr => self.control_loop(node, None),
            K::BreakExpr | K::ContinueExpr => self.loop_exit(node),
            K::InterpExpr => self.interpolation(node),
            K::PackExpr => self.pack_module(node),
            K::UnpackExpr => self.unpack_module(node),
            K::ParenExpr => {
                let ty = self.infer_with_hint(children[0], hint);
                self.propagate_pure_impl_paren(children[0].range(), node.range());
                ty
            }
            K::UnitExpr => Type::lang(Lang::Unit),
            K::TupleExpr => {
                let tuple = Type::Tuple(children.iter().map(|c| self.infer(c)).collect());
                let captures = self.captures_of(&tuple);
                self.data_value(&tuple, captures)
            }
            K::RangeExpr => self.range_expr(node, false),
            K::ListExpr if super::range_list(node).is_some() => {
                self.range_expr(super::range_list(node).expect("checked"), true)
            }
            K::ListExpr if super::comprehension(node).is_some() => {
                let strict = super::comprehension(node).expect("checked");
                self.for_expr(strict, true, None)
            }
            K::ForExpr => self.for_expr(node, false, None),
            K::ListExpr => {
                let item = self.fresh();
                let mut captures = super::ty::Norm::default();
                for child in children {
                    let actual = self.check_value(child, &item);
                    let held = self.captures_of(&actual);
                    captures.entries.extend(held.entries);
                    captures.tails.extend(held.tails);
                }
                self.data_value(&Type::app(Type::lang(Lang::List), item), captures)
            }
            K::AnnotExpr => {
                let annotation = children.iter().skip(1).find(|c| is_type(c.kind));
                let ty = annotation.map_or(Type::Error, |t| self.annotation(t));
                self.check(children[0], &ty);
                if let Some(annotation) = annotation {
                    self.wire_codec(children[0], annotation, &ty);
                }
                ty
            }
            K::FieldExpr => self.field(node, children[0]),
            K::IndexExpr => self.index_expr(node),
            K::AccessorExpr => self.accessor(node, None),
            K::QuestionExpr => self.question(node, children[0]),
            K::AppExpr if super::holes::has_hole(node) => self.apply_hole(node, None),
            K::AppExpr => {
                let arguments = super::children::arguments(&children[1..]);
                self.apply(children[0], &arguments, hint)
            }
            K::HoleExpr | K::PlaceholderExpr => self.hole_expr(node),
            K::PrefixExpr => self.prefix(node, &children),
            K::TodoExpr => self.todo(node),
            K::SectionExpr => self.section(node, None),
            K::OperatorSection => self.operator_section(node, None),
            K::RecordExpr => self.record(node, None),
            K::FunExpr => self.lambda(node, None),
            K::ClauseFunExpr => self.clause_function(node, None),
            K::Block => self.block(node, None),
            K::MatchExpr => self.match_expr(node, None),
            K::TryExpr => self.try_expr(node, None),
            K::ResultExpr => self.result_expr(node, None),
            K::CatchExpr => self.catch_expr(node, None),
            K::IfExpr => {
                let ty = self.fresh();
                self.if_expr(node, &ty);
                ty
            }
            K::TaskExpr => self.task(node, None),
            K::LazyExpr => self.lazy_expr(node, None),
            K::DoExpr => self.do_expr(node, None),
            K::ScopeExpr => self.scope_expr(node, None),
            K::MutExpr => self.mut_block(node, None),
            K::ProvideExpr => self.provide(node, None),
            K::OpenExpr => self.open_module(node),
            _ => Type::Error,
        }
    }

    pub fn list_item(&self, t: &Type) -> Option<Type> {
        let (bare, captures) = self.whnf_captured(t);
        match bare {
            Type::App { head, arg } if self.whnf(&head).is_lang(Lang::List) => Some(
                captures
                    .as_ref()
                    .map_or_else(|| *arg.clone(), |c| self.data_field(&arg, c)),
            ),
            _ => None,
        }
    }

    /// `(r, e, a)` of `Eff r e a`.
    /// What a `Layer` needs, how it fails and what it makes.
    pub fn layer_parts(&self, t: &Type) -> Option<(Type, Type, Type)> {
        let t = self.borrowed_whnf(t);
        let (head, args) = t.spine();
        match args[..] {
            [n, e, o] if head.is_lang(Lang::Layer) => Some((n.clone(), e.clone(), o.clone())),
            _ => None,
        }
    }

    /// Observe a known task beyond ordinary bounded head reduction. The
    /// finite productivity certificate only justifies continuing epsilon
    /// normalization; the actual Eff spine, never P itself, supplies its rows
    /// and result. Forall remains a source polymorphism boundary.
    pub(in crate::types) fn known_eff_parts(&self, ty: &Type) -> Option<(Type, Type, Type)> {
        let parts = |ty: &Type| {
            let (head, args) = ty.spine();
            match args[..] {
                [services, errors, result] if head.is_lang(Lang::Eff) => {
                    Some((services.clone(), errors.clone(), result.clone()))
                }
                _ => None,
            }
        };
        let mut head = self.whnf(ty);
        if let Some(parts) = parts(&head) {
            return Some(parts);
        }
        if matches!(head, Type::Forall { .. } | Type::Fun { .. }) {
            return None;
        }
        let mut next = self.whnf(&head);
        // most types end here: only a head that still reduces needs the certificate
        if next == head || !self.productive_type_head(&head) {
            return None;
        }
        loop {
            if let Some(parts) = parts(&next) {
                return Some(parts);
            }
            if next == head || matches!(next, Type::Forall { .. } | Type::Fun { .. }) {
                return None;
            }
            head = next;
            next = self.whnf(&head);
        }
    }

    pub fn eff_parts(&self, t: &Type) -> Option<(Type, Type, Type)> {
        let t = self.borrowed_whnf(t);
        let (head, args) = t.spine();
        match args[..] {
            [r, e, a] if head.is_lang(Lang::Eff) => Some((r.clone(), e.clone(), a.clone())),
            _ => None,
        }
    }

    fn if_expr(&mut self, node: &Node, expected: &Type) {
        let children: Vec<&Node> = node.nodes().collect();
        if let Some(condition) = children.first() {
            self.check(condition, &Type::lang(Lang::Bool));
        }
        // each branch runs where the condition gave its result
        let fact = children.first().and_then(|c| self.proof_condition(c));
        let fact = fact.as_ref();
        let Some(&otherwise) = children.get(2) else {
            let before = self.ownership_snapshot();
            let before_proof = self.proof_snapshot();
            let (unit, span) = (Type::lang(Lang::Unit), self.span(node));
            let keyword = node.child_tokens().find(|t| t.kind == K::IfKw);
            let keyword = keyword.map_or(span, |t| self.token_span(t));
            let why = |_: &str| "an `if` without `else` is `Unit`".to_string();
            let since = self.diagnostics.len();
            // one mismatch: of the whole `if` when its place wants a value
            let fits = self.expect(&unit, expected, span);
            self.explain_since(since, expected, keyword, &why);
            if let Some(then) = children.get(1) {
                self.proof_push_fact(fact, true);
                if fits {
                    let since = self.diagnostics.len();
                    self.check(then, &unit);
                    self.explain_since(since, &unit, keyword, &why);
                } else {
                    self.infer(then);
                }
            }
            let then_proof = self.proof_snapshot();
            self.proof_restore(&before_proof);
            self.proof_push_fact(fact, false);
            let else_proof = self.proof_snapshot();
            self.proof_join_branches(&before_proof, &[then_proof, else_proof]);
            let then_snap = self.ownership_snapshot();
            self.ownership_join_branches(&before, &[then_snap, before.clone()], span);
            return;
        };
        self.redundant_else(node, &children, otherwise);
        let before = self.ownership_snapshot();
        let before_proof = self.proof_snapshot();
        let mut branch_snaps = Vec::new();
        let mut proof_snaps = Vec::new();
        // an inferred `if` takes the type of its `then` branch
        let open = matches!(self.store.resolve(expected), Type::Meta(_));
        if let Some(then) = children.get(1) {
            self.proof_push_fact(fact, true);
            if self.check_if_branch(node, then, expected) {
                branch_snaps.push(self.ownership_snapshot());
                proof_snaps.push(self.proof_snapshot());
            } else {
                // Ambiguous braced branch: stay conservative so it never looks like an exit.
                proof_snaps.push(before_proof.clone());
            }
        }
        for branch in children.iter().skip(2) {
            self.ownership_restore(&before);
            self.proof_restore(&before_proof);
            self.proof_push_fact(fact, false);
            let since = self.diagnostics.len();
            if !self.check_if_branch(node, branch, expected) {
                proof_snaps.push(before_proof.clone());
                continue;
            }
            branch_snaps.push(self.ownership_snapshot());
            proof_snaps.push(self.proof_snapshot());
            if open {
                let then = self.span(children[1]);
                self.explain_since(since, expected, then, &|t| {
                    format!("the `then` branch has type `{t}`")
                });
            }
        }
        if !branch_snaps.is_empty() {
            self.ownership_join_branches(&before, &branch_snaps, self.span(node));
        }
        if proof_snaps.is_empty() {
            self.proof_restore(&before_proof);
        } else {
            self.proof_join_branches(&before_proof, &proof_snaps);
        }
    }

    /// `fun p … -> body`.
    pub fn lambda(&mut self, node: &Node, expected: Option<&Type>) -> Type {
        let params: Vec<&Node> = node
            .nodes()
            .filter(|n| super::patterns::is_pattern(n.kind))
            .collect();
        let body = node.nodes().find(|n| n.kind == K::Block);
        self.function(&params, body, expected, node)
    }

    /// A function from its parameters, as `fun` or a `let` with parameters
    /// writes it. Every parameter is a stage of a curried arrow; the expected
    /// type decides each stage's arrow. The body runs at the last stage, so
    /// its runtime calls must fit the last arrow; without an expected type
    /// that arrow is runtime exactly when the body makes a runtime call.
    pub fn function(
        &mut self,
        params: &[&Node],
        body: Option<&Node>,
        expected: Option<&Type>,
        node: &Node,
    ) -> Type {
        let params: Vec<Option<&Node>> = params.iter().copied().map(Some).collect();
        let body = |c: &mut Self, rest: Option<Type>| match (rest, body) {
            (Some(rest), Some(body)) => {
                c.check(body, &rest);
                rest
            }
            (None, Some(body)) => c.infer(body),
            (_, None) => Type::Error,
        };
        self.function_with(&params, body, expected, node)
    }

    /// [`Self::function`] with a body that checks against the result type
    /// the stages leave, if known; a `None` parameter binds nothing.
    pub fn function_with(
        &mut self,
        params: &[Option<&Node>],
        body: impl FnOnce(&mut Self, Option<Type>) -> Type,
        expected: Option<&Type>,
        node: &Node,
    ) -> Type {
        let mut body = Some(body);
        let mut once =
            |c: &mut Self, _: &Stages, rest| body.take().map_or(Type::Error, |b| b(c, rest));
        self.function_typed(params, &mut once, expected, node)
    }

    /// [`Self::function_with`] whose body also gets the type of each
    /// parameter, which it may read without binding a name. The body is
    /// called once; taken as a `dyn`, this is one function for every
    /// caller, not a copy for each.
    pub fn function_typed(
        &mut self,
        params: &[Option<&Node>],
        body: &mut Body<'_, 'c>,
        expected: Option<&Type>,
        node: &Node,
    ) -> Type {
        // the body recurses into nested functions: only what it needs back
        // stays on this frame, so each level of nesting costs little stack
        let mut open = self.open_function(params, expected, node);
        let rest = open.rest.take();
        let result = body(self, &open.stages, rest);
        self.close_function(open, result, node)
    }

    /// The stages of a function before its body is checked.
    #[allow(clippy::too_many_lines)]
    fn open_function(
        &mut self,
        params: &[Option<&Node>],
        expected: Option<&Type>,
        node: &Node,
    ) -> Box<OpenFunction> {
        let saved = mem::take(&mut self.cx.runtime);
        let perf_mark = self.cx.performed.len();
        let mark = self.cx.locals.len();
        let givens = self.classes.givens.len();
        let uses = self.uses_mark();
        let keyword = self.use_keyword(node);
        self.enter_apart(super::mutation::Apart::Function(keyword));
        self.cx
            .regions
            .defer_owners
            .push(super::regions::DeferOwner::Barrier(
                super::regions::DeferBarrier::Function(keyword),
            ));
        self.begin_reader();
        let mut rest = expected.cloned();
        let mut expected_once = mem::take(&mut self.cx.ownership.expecting_once);
        if let Some(ref exp) = rest
            && let Some(inner) = self.once_parts(exp)
        {
            expected_once = true;
            rest = Some(inner);
        }
        let has_expected_reusable = !expected_once
            && rest
                .as_ref()
                .is_some_and(|t| !matches!(self.whnf(t), Type::Meta(_) | Type::Error));
        self.ownership_enter_closure(mark, expected_once, has_expected_reusable);
        let mut stages = Vec::new();
        // per stage: the locals below it, which it may close over, and its
        // expected type unless that is unknown
        let mut closures: Vec<(usize, Option<Type>)> = Vec::new();
        // the first stage whose expected type was unknown, and that type
        let mut unknown: Option<(usize, Type)> = None;
        // the arrow the expected type gives the last stage
        let mut last = None;
        let level = self.store.level;
        let mut given = self.given_param.take();
        for param in params {
            let target = rest.as_ref().map(|t| self.whnf(t));
            let known = rest.clone().filter(|t| {
                !matches!(target, Some(Type::Meta(_))) || self.whnf_captured(t).1.is_some()
            });
            closures.push((self.cx.locals.len(), known));
            let target = match target {
                Some(t @ Type::Forall { .. }) => {
                    self.store.level += 1;
                    Some(self.assume(&t))
                }
                other => other,
            };
            last = None;
            let (ty, effects) = match target {
                Some(Type::Fun {
                    param: ty,
                    effects,
                    stage,
                    result,
                    ..
                }) => {
                    let effects = effects.or_else(|| stage.empty_runtime_effects());
                    rest = Some(*result);
                    last = Some(effects.clone());
                    (*ty, effects)
                }
                Some(Type::Error) => (Type::Error, None),
                Some(meta @ Type::Meta(_)) => {
                    unknown.get_or_insert((stages.len(), meta));
                    rest = None;
                    (self.fresh(), None)
                }
                Some(other) => {
                    let shown = self.show(&other);
                    self.error(
                        codes::T003,
                        self.span(node),
                        format!("expected `{shown}`, found a function"),
                    );
                    rest = Some(Type::Error);
                    (Type::Error, None)
                }
                None => (given.take().unwrap_or_else(|| self.fresh()), None),
            };
            // only the first parameter is given
            given = None;
            if let Some(param) = param {
                self.bind_function_param(param, &ty);
            }
            stages.push((ty, effects));
        }
        let inferred = last.is_none();
        let mut stage = match last {
            Some(ref effects) => self.body_stage(effects.as_deref(), node, expected),
            None => self.open_stage(),
        };
        if matches!(last, Some(None)) {
            let mut held = super::ty::Norm::default();
            for (param_ty, _) in &stages {
                let mut reached = self.parameter_captures(param_ty);
                reached.entries.retain(|(_, atom)| {
                    matches!(
                        self.atom_kind(atom, &[]),
                        Some(super::kinds::Kind::Region | super::kinds::Kind::CaptureRow)
                    )
                });
                super::regions::merge_live(&mut held, reached);
            }
            stage.services = super::regions::add_live(&stage.services, held);
        }
        stage.storage.infer = inferred;
        self.loan_stage(node, &mut stage);
        if let Some(provide_base) = self.cx.regions.immediate_provide.take() {
            stage.provides = provide_base;
        }
        self.live_bound(&mut stage, closures.last().and_then(|c| c.1.as_ref()));
        // `o?` in the body returns from this function, so it fixes the result type
        let inferred_result = rest.is_none();
        let returns = rest.clone().unwrap_or_else(|| self.fresh());
        stage.returns = Some(returns.clone());
        let owner_mark = self.enter_owner_arrows(node.range(), &stages, &stage.services);
        let outer = mem::replace(&mut self.cx.stage, stage);
        Box::new(OpenFunction {
            saved,
            perf_mark,
            owner_mark,
            mark,
            givens,
            uses,
            rest,
            stages,
            closures,
            unknown,
            level,
            inferred,
            inferred_result,
            returns,
            outer,
        })
    }

    /// The `use` keyword of the function of a `use` statement, the rest of
    /// a block that names no function.
    fn use_keyword(&self, node: &Node) -> Option<source::Span> {
        (node.child_tokens())
            .find(|t| t.kind == K::UseKw)
            .map(|t| self.token_span(t))
    }

    /// The function's type once its body has `result`.
    #[allow(clippy::too_many_lines)]
    fn close_function(&mut self, open: Box<OpenFunction>, result: Type, node: &Node) -> Type {
        let OpenFunction {
            saved,
            perf_mark,
            owner_mark,
            mark,
            givens,
            uses,
            rest: _,
            mut stages,
            closures,
            unknown,
            level,
            inferred,
            inferred_result,
            returns,
            outer,
        } = *open;
        let mut inner = mem::replace(&mut self.cx.stage, outer);
        if inner.pure.is_some() {
            if inner.storage.at_once {
                self.typing.storage_at_once.insert(node.range());
            } else if !inner.storage.pending_at_once.is_empty() {
                let pending = mem::take(&mut inner.storage.pending_at_once);
                self.typing
                    .pending_widened_at_once
                    .push((node.range(), pending));
            }
        } else if inner.runtime
            && let Some((_, Some(eff))) = stages.last()
            && let Some(id) = eff.widened_from_pure
        {
            if inner.direct_runtime || inner.runtime_call_ranges.is_empty() {
                self.cx.forced_runtime.push(id);
            } else {
                self.typing
                    .pending_forced_runtime
                    .push((id, mem::take(&mut inner.runtime_call_ranges)));
            }
        }
        self.typing.owner_stack.truncate(owner_mark);
        if inferred_result && self.unify(&returns, &result).is_err() {
            let (returns, result) = (self.show(&returns), self.show(&result));
            self.error(
                codes::T003,
                self.span(node),
                format!(
                    "`?` in this function returns `{returns}`, but its body has type `{result}`"
                ),
            );
        }
        if inferred && let Some(stage) = stages.last_mut() {
            stage.1 = Self::stage_effects(&inner);
            if inner.runtime
                && !inner.direct_runtime
                && !inner.runtime_call_ranges.is_empty()
                && let Some(eff) = stage.1.as_deref_mut()
                && !eff.sync
                && eff.local_region().is_none()
                && eff.widened_from_pure.is_none()
                && let Some(id) = eff.services.inference_meta_root()
            {
                eff.widened_from_pure = Some(id);
                self.typing
                    .pending_forced_runtime
                    .push((id, mem::take(&mut inner.runtime_call_ranges)));
            }
        }
        let regions = match stages.last().and_then(|(_, e)| e.as_ref()?.local_region()) {
            Some(region) => vec![region.clone()],
            None => (stages.iter())
                .filter_map(|(param, _)| self.storage_shape(param)?.region().cloned())
                .collect(),
        };
        if !regions.is_empty() {
            let enclosing = self.cx.stage.storage.bound.clone();
            let helper = RegionName::Helper { regions, enclosing };
            self.cx.region_names.push((node.range(), helper));
        }
        self.cx.regions.defer_owners.pop();
        self.leave_apart();
        let closures: Vec<_> = closures
            .into_iter()
            .enumerate()
            .map(|(i, (locals, expected))| {
                let mut held = self.held_since(uses, locals);
                if node.kind == K::ClauseFunExpr {
                    // The implicit subject reads every argument in the final
                    // stage, so each partial application holds the earlier ones.
                    held.extend(stages[..i].iter().map(|(t, _)| (None, t.clone())));
                }
                (held, expected)
            })
            .collect();
        let span = self.span(node);
        let wrap_once = self.ownership_leave_closure(span);
        self.cx.locals.truncate(mark);
        self.classes.givens.truncate(givens);
        self.cx.runtime = saved;
        self.cx.performed.truncate(perf_mark);
        self.end_reader(&result, span);
        let result = self.curry(stages, closures, unknown.as_ref(), result, span);
        let result = if wrap_once {
            self.wrap_once(result)
        } else {
            result
        };
        self.store.level = level;
        result
    }

    /// The arrows of a function's stages around its result; each stage is a
    /// closure over the locals it uses.
    fn curry(
        &mut self,
        stages: Vec<(Type, Option<Box<super::ty::Effects>>)>,
        closures: Vec<(Held, Option<Type>)>,
        unknown: Option<&(usize, Type)>,
        result: Type,
        span: source::Span,
    ) -> Type {
        let key = super::typing::range(span);
        let modes = stages
            .iter()
            .enumerate()
            .map(|(idx, (_, e))| {
                if let Some(eff) = e.as_deref()
                    && eff.widened_from_pure.is_some()
                {
                    self.typing
                        .pending_widened_stages
                        .push((key, idx, eff.clone()));
                }
                super::ty::stage_of(e.as_deref())
            })
            .collect();
        self.typing.stages.insert(key, modes);
        let mut ty = result;
        for (i, ((param, effects), (held, expected))) in
            stages.into_iter().zip(closures).enumerate().rev()
        {
            let (effects, stage) =
                super::ty::canonicalize_fun_effects(effects, super::ty::ArrowStage::Pure);
            ty = Type::Fun {
                param_name: ParamName::none(),
                param: Box::new(param),
                effects,
                stage,
                result: Box::new(ty),
            };
            ty = self.close_over(ty, held, expected, "function", span);
            if let Some((j, meta)) = unknown
                && *j == i
            {
                ty = self.take_unknown_stage(meta, ty, span);
            }
        }
        ty
    }
}

impl Checker<'_> {
    /// The type of a number literal: a concrete numeric type when suffixed
    /// (`i8`, `u64`, `f32`, …), otherwise any numeric type, a floating one
    /// when it has a fraction.
    pub fn number(&mut self, node: &Node, text: &str) -> Type {
        let span = self.span(node);
        if let Some(num) = split_number_suffix(text).1 {
            let fractional = num.fractional();
            let value = (!fractional)
                .then(|| numeric::integer_value(text))
                .flatten();
            self.suffixed_number_literal(span, num, value, fractional, false)
        } else if numeric::is_integer_literal(text) {
            self.number_literal(span, numeric::integer_value(text), false, false)
        } else {
            self.number_literal(span, None, true, false)
        }
    }
}

/// The type of a literal; a number literal's is [`Checker::number`]'s.
pub fn literal_type(token: Option<K>) -> Type {
    match token {
        Some(K::Number) => Type::lang(Lang::Float),
        Some(K::BigInt) => Type::lang(Lang::BigInt),
        Some(K::String) => Type::lang(Lang::String),
        Some(K::TrueKw | K::FalseKw) => Type::lang(Lang::Bool),
        _ => Type::Error,
    }
}

pub fn eff(services: Type, errors: Type, result: Type) -> Type {
    Type::apps(Type::lang(Lang::Eff), [services, errors, result])
}
