//! `for { clauses } yield e`: each `p <- source` takes the elements of an
//! `Iterable` source and skips those `p` does not match, a guard `if c`
//! skips the element unless `c`, and `let` scopes over the rest. The body
//! runs when the sequence is iterated, so it makes Sync calls alone, reading
//! the services of the stage that built it; a lazy `Seq` holds what it
//! uses, a strict `[for …]` is a `List` built at once.

use crate::types::Elem;
use std::mem;

use super::Checker;
use super::do_notation::bind_key;
use super::effects::{Site, Stage};
use super::mutation::Apart;
use super::ty::{Row, Type};
use crate::diagnostics::codes;
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::lang::Lang;

/// The clauses of a `for` and its element or `do` body.
pub fn for_parts(node: &Node) -> (impl Iterator<Item = &Node>, Option<&Node>) {
    let mut parts = node.nodes();
    let clauses = parts.next().into_iter().flat_map(Node::nodes);
    (clauses, parts.next())
}

/// Whether a `for` runs a `do` body instead of yielding elements.
pub fn is_loop(node: &Node) -> bool {
    node.has_token(K::DoKw)
}

/// The `for` of `[for …]`, a strict comprehension, if `list` is one.
pub fn comprehension(list: &Node) -> Option<&Node> {
    let mut items = list.nodes();
    match (items.next(), items.next()) {
        (Some(only), None) if only.kind == K::ForExpr => Some(only),
        _ => None,
    }
}

impl Checker<'_> {
    /// The services a stage lends to code that runs later: those marked
    /// `@sync reader`, which only read. None without a module that declares one.
    fn reader(&self) -> Type {
        let entries: Vec<_> = self
            .sync_services
            .iter()
            .filter(|s| s.reader)
            .map(|s| (Elem::named(&s.label), Type::con(&s.module, &s.name)))
            .collect();
        Type::Row(Row::closed(entries))
    }

    pub fn for_expr(&mut self, node: &Node, strict: bool, expected: Option<&Type>) -> Type {
        if is_loop(node) {
            return self.for_loop(node, expected);
        }
        let mark = self.cx.locals.len();
        let uses = self.uses_mark();
        let saved = mem::take(&mut self.cx.runtime);
        let perf_mark = self.cx.performed.len();
        let stage = self.for_stage(strict);
        let outer = mem::replace(&mut self.cx.stage, stage);
        // a lazy sequence runs its body when iterated; `[for …]` runs it now
        let before_proof = strict.then(|| self.proof_snapshot());
        if strict {
            self.enter_settled();
        } else {
            self.enter_apart(Apart::Sequence);
        }
        self.cx
            .regions
            .defer_owners
            .push(super::regions::DeferOwner::Barrier(
                super::regions::DeferBarrier::Sequence,
            ));
        let (clauses, element) = for_parts(node);
        self.ownership_enter_loop(mark);
        for clause in clauses {
            self.for_clause(clause);
        }
        let item = expected.and_then(|e| {
            if strict {
                self.list_item(e)
            } else {
                self.seq_item(e)
            }
        });
        let item = match (element, item) {
            (Some(body), Some(item)) => {
                self.check(body, &item);
                item
            }
            (Some(body), None) => self.infer(body),
            (None, _) => Type::Error,
        };
        self.cx.regions.defer_owners.pop();
        if strict {
            self.leave_settled();
            if let Some(before) = before_proof {
                self.proof_restore(&before);
            }
        } else {
            self.leave_apart();
        }
        let inner = mem::replace(&mut self.cx.stage, outer);
        self.cx.runtime = saved;
        let performed: Vec<_> = self.cx.performed.drain(perf_mark..).collect();
        let mut held = self.held_since(uses, mark);
        let mut region = None;
        if inner.only_sync.is_some() && inner.calls > 0 {
            let entries = self.performed_readers(&performed);
            if !entries.is_empty() {
                let span = self.span(node);
                let reader_row = Type::Row(Row::closed(entries));
                self.perform(&reader_row, &Type::empty_row(), span);
                if !strict {
                    self.typing.sync_generators.insert(node.range());
                    let reader = self.reader_region(span);
                    held.push((None, reader.clone()));
                    region = Some(reader);
                }
            }
        }
        self.ownership_leave_locals(mark, self.span(node));
        self.ownership_leave_loop(false, self.span(node));
        self.cx.locals.truncate(mark);
        if strict {
            return Type::app(Type::lang(Lang::List), item);
        }
        let seq = Type::app(Type::lang(Lang::Seq), item);
        let seq = self.close_over(seq, held, expected.cloned(), "sequence", self.span(node));
        match region {
            Some(region) if expected.is_none() => self.read_through(seq, &region),
            _ => seq,
        }
    }

    fn for_stage(&mut self, strict: bool) -> Stage {
        let (reason, sync_reason) = if strict {
            (
                "a `[for …]` list is built from pure clauses: bind the result of a runtime call with `let` before it",
                "a `[for …]` list makes Sync calls alone: bind the result of a runtime call with `let` before it",
            )
        } else {
            (
                "the clauses of `for` run when the sequence is iterated, outside this function: bind the result of a runtime call with `let` before it",
                "the clauses of `for` run when the sequence is iterated, where only Sync calls run: bind the result of a runtime call with `let` before it",
            )
        };
        // a non-pure stage lends its `@sync reader` services to the clauses
        if self.cx.stage.pure.is_none() {
            let reader_row = self.reader();
            let mut stage = self.bounded_stage(reader_row, Type::empty_row(), Site::Inferred);
            stage.only_sync = Some(sync_reason);
            stage
        } else {
            let mut stage = Stage::pure(reason);
            self.sites.push(Site::Pure {
                name: None,
                reason: reason.to_owned(),
                in_mut: false,
                arrow: None,
            });
            stage.site = self.sites.len() - 1;
            stage
        }
    }

    fn performed_readers(&mut self, performed: &[(Type, Type)]) -> Vec<(Elem, Type)> {
        let mut entries: Vec<(Elem, Type)> = Vec::new();
        for (services, _) in performed {
            for (label, ty) in self.store.normalize(services).entries {
                if self
                    .sync_services
                    .iter()
                    .any(|s| s.reader && label.name() == Some(&s.label))
                    && !entries.iter().any(|(existing, _)| existing == &label)
                {
                    entries.push((label, ty));
                }
            }
        }
        entries
    }

    /// `for { clauses } do body`: the body runs for each element, here and
    /// now, so the clauses and the body may make runtime calls.
    fn for_loop(&mut self, node: &Node, expected: Option<&Type>) -> Type {
        let mark = self.cx.locals.len();
        self.enter_loop_node(node, Type::lang(Lang::Unit), false);
        self.ownership_enter_loop(mark);
        let (clauses, body) = for_parts(node);
        for clause in clauses {
            self.for_clause(clause);
        }
        let unit = Type::lang(Lang::Unit);
        if let Some(body) = body {
            self.check(body, &unit);
        }
        self.ownership_leave_locals(mark, self.span(node));
        self.ownership_leave_loop(false, self.span(node));
        self.leave_loop();
        self.cx.locals.truncate(mark);
        if let Some(expected) = expected {
            self.expect(&unit, expected, self.span(node));
        }
        unit
    }

    fn for_clause(&mut self, clause: &Node) {
        match clause.kind {
            K::BindStmt => {
                let mut children = clause.nodes();
                let (pattern, source) = (children.next(), children.next());
                let (start, end) = bind_key(clause);
                let span = Span::new(self.file, start, end);
                let iter = self.prelude_method(Lang::Iter, span);
                let Type::Fun { param, result, .. } = self.whnf(&iter) else {
                    return;
                };
                if let Some(source) = source {
                    self.check(source, &param);
                }
                let elements = self.instantiate(&result, span);
                let element = self.seq_item(&elements).unwrap_or(Type::Error);
                // a pattern that does not match skips the element
                if let Some(pattern) = pattern {
                    self.bind_pattern(pattern, &element);
                }
            }
            K::GuardStmt => {
                if let Some(condition) = clause.nodes().next() {
                    self.check(condition, &Type::lang(Lang::Bool));
                }
            }
            K::LetDecl => self.restricted_let(clause, None, &[], "`for` clauses"),
            _ => self.error(
                codes::T019,
                self.span(clause),
                "a clause of `for` is `x <- source`, a guard `if c` or a `let`",
            ),
        }
    }

    /// `a` of `Seq a`.
    pub fn seq_item(&self, t: &Type) -> Option<Type> {
        match self.whnf(t) {
            Type::App { head, arg } if self.whnf(&head).is_lang(Lang::Seq) => Some(*arg),
            _ => None,
        }
    }
}
