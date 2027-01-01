//! Reach of a private cell through checked values. A type annotation may hide
//! a representation, but it does not change the environment of the value.

use super::names::each_storage_region;
use super::{Checker, K, Lang, Node, Span, Type};
use crate::diagnostics::Severity;
use crate::types::records::braced_record_entry;
use crate::types::ty::Norm;

impl Checker<'_> {
    /// A callback gets a handle of a block that is not its own. The region is
    /// private storage to it too, so a closure or a value that reaches the
    /// handle keeps it in its type.
    pub(in crate::types) fn open_handles(
        &mut self,
        skolems: &[(String, Type)],
        body: &Type,
        at: Span,
    ) {
        let regions = &mut self.cx.regions;
        each_storage_region(body, &mut |region| {
            if let Type::Skolem(id) = region
                && skolems.iter().any(|(_, skolem)| skolem == region)
                && !regions.callback_regions.contains(id)
            {
                regions.callback_regions.push(*id);
                regions.storage_blocks.push((*id, at));
            }
        });
    }

    /// An implicit local value bound may mention private storage. A written
    /// capture qualifier still constrains the value. Its destination is
    /// checked independently at a store, an effectful call or a region exit.
    pub(in crate::types) fn expect_storage_value(
        &mut self,
        actual: &Type,
        expected: &Type,
        span: Span,
    ) -> bool {
        if self.cx.regions.open_storage.is_empty() || self.whnf_captured(expected).1.is_some() {
            return self.expect(actual, expected, span);
        }
        let with_private = self.retain_storage(expected, [actual]);
        self.expect(actual, &with_private, span)
    }

    /// Keep the checked value at a join or ascription even when the expected
    /// type only describes a public existential, dictionary or callable.
    pub(in crate::types) fn storage_value(&mut self, node: &Node, ty: Type) -> Type {
        if self.cx.regions.storage_blocks.is_empty() || self.scalar(&ty) {
            return ty;
        }
        if matches!(node.kind, K::AppExpr | K::RecordExpr) {
            let head = self.whnf(&ty);
            let (local, args) = head.spine();
            if local.is_lang(Lang::LocalStorage)
                && let [region, _] = args[..]
            {
                let origin = (region.clone(), self.span(node));
                if !self.cx.regions.storage_origins.contains(&origin) {
                    self.cx.regions.storage_origins.push(origin);
                }
            }
        }
        let mut held = self.captures_of(&ty);
        self.storage_children(node, &mut held);
        self.filter_private_regions(&mut held);
        if held.entries.is_empty() {
            return ty;
        }
        self.cx
            .regions
            .storage_values
            .insert(node.range(), held.clone());
        self.private_storage_bound(&ty, held).unwrap_or(ty)
    }

    fn storage_children(&self, node: &Node, held: &mut Norm) {
        let mut add = |value: &Node| {
            if let Some(captures) = self.cx.regions.storage_values.get(&value.range()) {
                held.entries.extend_from_slice(&captures.entries);
            }
        };
        match node.kind {
            K::Block if self.typing.braced_records.contains(&node.range()) => {
                for stmt in node.nodes() {
                    if let Some((_, value)) = braced_record_entry(stmt) {
                        add(value);
                    }
                }
            }
            K::Block | K::DoExpr | K::OpenExpr | K::UnpackExpr => {
                if let Some(value) = node.nodes().last() {
                    add(value);
                }
            }
            K::ParenExpr | K::AnnotExpr | K::QuestionExpr | K::IndexExpr | K::ResultExpr => {
                if let Some(value) = node.nodes().next() {
                    add(value);
                }
            }
            K::IfExpr => node.nodes().skip(1).for_each(add),
            K::MatchExpr | K::TryExpr | K::CatchExpr => {
                for child in node.nodes() {
                    if child.kind == K::MatchArm {
                        if let Some(body) = child.nodes().find(|n| n.kind == K::Block) {
                            add(body);
                        }
                    } else if node.kind != K::MatchExpr {
                        add(child);
                    }
                }
            }
            K::TupleExpr | K::ListExpr => node.nodes().for_each(add),
            K::RecordExpr => node
                .nodes()
                .filter_map(|field| field.nodes().next())
                .for_each(add),
            _ => {}
        }
    }

    /// A signed local or a redundant ascription keeps the value's actual reach.
    pub(in crate::types) fn storage_ascription(&self, node: &Node, ty: Type) -> Type {
        if self.cx.regions.storage_values.is_empty() {
            return ty;
        }
        let mut held = self
            .cx
            .regions
            .storage_values
            .get(&node.range())
            .cloned()
            .unwrap_or_default();
        self.storage_children(node, &mut held);
        self.private_storage_bound(&ty, held).unwrap_or(ty)
    }

    pub(in crate::types) fn filter_private_regions(&self, held: &mut Norm) {
        held.entries.retain(|(_, item)| matches!(self.store.resolve(item), Type::Skolem(s) if self.cx.regions.storage_blocks.iter().any(|(id, _)| *id == s)));
        held.tails.clear();
        held.sort();
        held.entries.dedup_by(|a, b| a.0 == b.0);
    }

    /// Local-state helpers may write their arguments or previously applied
    /// arguments into their region. A runtime call may retain them externally.
    pub(in crate::types) fn check_storage_call(
        &mut self,
        function: &Type,
        argument: &Type,
        span: Span,
    ) {
        if self.cx.regions.open_storage.is_empty() {
            return;
        }
        let Type::Fun {
            effects: Some(effects),
            ..
        } = self.whnf(function)
        else {
            return;
        };
        if self.diagnostics.iter().any(|d| {
            d.severity == Severity::Error
                && d.span.is_some_and(|s| {
                    s.file == span.file && s.start >= span.start && s.end <= span.end
                })
        }) {
            return;
        }
        // a row variable still open takes the region of a callback as
        // `mut s`, whose type then keeps it from leaving the block
        if effects.local_region().is_none() && self.open_row(&effects.services) {
            return;
        }
        let mut held = self.captures_of(argument);
        if let Some(environment) = self.bound_captures(function) {
            self.capture_row(&environment, &mut held);
        }
        self.check_stored_regions(held, effects.local_region(), span);
    }

    /// A value written to a slot may reach the destination or an enclosing
    /// region. Outer and owner-confined cells outlive every younger block.
    pub(in crate::types) fn check_storage_store(
        &mut self,
        value: &Type,
        destination: Option<&Type>,
        span: Span,
    ) {
        if self.cx.regions.storage_blocks.is_empty() {
            return;
        }
        self.check_stored_regions(self.captures_of(value), destination, span);
    }

    pub(in crate::types) fn check_binding_initializer(
        &mut self,
        body: Option<&Node>,
        ty: Type,
    ) -> Type {
        let Some(body) = body else { return ty };
        self.check(body, &ty);
        self.storage_ascription(body, ty)
    }

    /// A legacy mutable binding outlives every block entered after it was
    /// declared. Keep the actual reach of successful writes on later reads.
    pub(in crate::types) fn check_binding_store(&mut self, value: &Node, ty: &Type, index: usize) {
        let actual = self.check_value(value, ty);
        if self.cx.regions.open_storage.is_empty() {
            return;
        }
        let owner = self
            .cx
            .regions
            .open_storage
            .iter()
            .rev()
            .find(|(_, first_local)| *first_local <= index)
            .map(|(id, _)| Type::Skolem(*id));
        if self.check_stored_regions(self.captures_of(&actual), owner.as_ref(), self.span(value)) {
            self.cx.locals[index].ty = self.retain_storage(&self.cx.locals[index].ty, [&actual]);
        }
    }

    fn check_stored_regions(
        &mut self,
        mut held: Norm,
        destination: Option<&Type>,
        span: Span,
    ) -> bool {
        self.filter_private_regions(&mut held);
        let destination = destination.map(|r| self.store.resolve(r));
        for (_, region) in held.entries {
            let Type::Skolem(id) = region else { continue };
            if destination.as_ref() == Some(&region) {
                continue;
            }
            let nested_destination = destination.as_ref().and_then(|d| {
                self.cx
                    .regions
                    .open_storage
                    .iter()
                    .position(|&(s, _)| *d == Type::Skolem(s))
            });
            let source = self
                .cx
                .regions
                .open_storage
                .iter()
                .position(|&(s, _)| s == id);
            if !matches!((source, nested_destination), (Some(source), Some(dest)) if source <= dest)
            {
                self.region_escape(id, "the destination can outlive the stored value", span);
                return false;
            }
        }
        true
    }
}
