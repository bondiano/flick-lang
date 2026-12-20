//! Generative state regions and the modes of structural record slots.
//!
//! The private constructors cannot be named by a Flick program. Keeping the
//! payload in the ordinary type tree makes substitution, row unification and
//! interface publication preserve each field's mode and each arrow's region.

use std::mem;

use crate::diagnostics::codes;
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::fields::FieldMode;
use crate::syntax::kind::SyntaxKind as K;
use flick_ir::StorageOwner;

use super::Checker;
use super::convert::TyVar;
use super::effects::sealed::SealedEffect;
use super::kinds::Kind;
use super::lang::Lang;
use super::ty::{Row, Type};
use super::typing::range;

mod exclusive;
mod names;
mod reach;
mod spread;
mod state;

pub(super) use names::RegionName;
pub(super) use state::{STATE, state_entry, state_region, without_region_state, without_state};

const STORAGE_MODULE: &str = "$storage";
#[derive(Clone, Debug, Default)]
pub(super) struct Permissions {
    pub bound: Vec<Type>,
    pub required: Option<Box<Type>>,
    /// Operations whose regions are still visible outside a nested block.
    pub observed: Vec<Type>,
    pub infer: bool,
    /// A step here runs on the runtime, a raise or a `try`: in a pure or
    /// Sync context its local code runs at once.
    pub at_once: bool,
    /// Widened-from-pure calls performed in a pure stage; trigger `at_once`
    /// only if their widened row settles to non-empty.
    pub pending_at_once: Vec<super::ty::Effects>,
    /// A local call or a raise here may fail.
    pub raises: bool,
    /// The loan whose callback this stage is the body of.
    pub loan: Option<Loan>,
    /// The regions of the exclusive loans around a shared loan's callback:
    /// it may read their mutable fields, never write them.
    pub reads: Vec<Type>,
}

/// A callback loan, seen from the body of its callback.
#[derive(Clone, Copy, Debug)]
pub(super) struct Loan {
    pub exclusive: bool,
    /// Where the loan starts.
    pub origin: Span,
    /// The `mut` blocks open around the callback: a loan started inside a
    /// block of the callback's own is an ordinary runtime call.
    pub blocks: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum ShapeOwner {
    Local(Type),
    Confined,
    Exclusive,
}

pub(super) struct StorageShape {
    pub(super) owner: ShapeOwner,
    pub(super) row: Row,
}

impl StorageShape {
    pub(super) fn region(&self) -> Option<&Type> {
        match &self.owner {
            ShapeOwner::Local(region) => Some(region),
            ShapeOwner::Confined | ShapeOwner::Exclusive => None,
        }
    }
}

pub(super) const fn mode_name(mode: FieldMode) -> &'static str {
    match mode {
        FieldMode::Plain => "immutable",
        FieldMode::Mutable => "mutable",
        FieldMode::Atomic => "atomic",
    }
}

pub(super) fn is_storage_slot(ty: &Type) -> bool {
    slot_parts(ty).0 != FieldMode::Plain
}

pub(super) fn slot_type(mode: FieldMode, field: Type) -> Type {
    let name = match mode {
        FieldMode::Plain => return field,
        FieldMode::Mutable => "Mutable",
        FieldMode::Atomic => "Atomic",
    };
    Type::app(Type::con(STORAGE_MODULE, name), field)
}

pub(super) fn slot_parts(ty: &Type) -> (FieldMode, &Type) {
    if let Type::App { head, arg } = ty
        && let Type::Con { module, name } = head.as_ref()
        && module == STORAGE_MODULE
    {
        match name.as_str() {
            "Mutable" => return (FieldMode::Mutable, arg),
            "Atomic" => return (FieldMode::Atomic, arg),
            _ => {}
        }
    }
    (FieldMode::Plain, ty)
}

impl Checker<'_> {
    /// Fresh block skolems use their binder position even for nested, identically
    /// named blocks. Signature regions retain their quantified name.
    pub(super) fn storage_region_name(&self, region: &Type) -> String {
        if let Type::Skolem(id) = self.store.resolve(region)
            && let Some(name) = self.typing.borrow_regions.get(&id)
        {
            return name.clone();
        }
        #[cfg(not(target_arch = "wasm32"))]
        if let Type::Skolem(id) = self.store.resolve(region)
            && let Some(key) = self.typing.scope_skolems.get(&id)
            && let Some(name) = self.typing.storage_blocks.get(key)
        {
            return name.clone();
        }
        match self.store.resolve(region) {
            Type::Skolem(s) => self
                .cx
                .regions
                .storage_blocks
                .iter()
                .find(|(id, _)| *id == s)
                .map_or_else(
                    || self.store.skolem_name(s).to_owned(),
                    |(_, span)| format!("mut@{}", span.start),
                ),
            other => self.show_exact(&other),
        }
    }

    #[allow(clippy::too_many_lines)]
    pub(super) fn mut_block(&mut self, node: &Node, expected: Option<&Type>) -> Type {
        let Some(body) = node.nodes().next() else {
            return Type::Error;
        };
        let name = node.child_tokens().find(|t| t.kind == K::Ident);
        let span = node
            .child_tokens()
            .find(|t| t.kind == K::MutKw)
            .map_or_else(|| self.span(node), |t| self.token_span(t));
        self.store.level += 1;
        let region = self.store.skolem(name.map_or("s", |n| n.text(self.text)));
        let Type::Skolem(id) = region else {
            unreachable!("fresh skolem")
        };
        self.cx.regions.rigid_kinds.push((id, Kind::Region));
        self.cx.regions.storage_blocks.push((id, span));
        #[cfg(not(target_arch = "wasm32"))]
        self.typing.scope_skolems.insert(id, node.range());
        self.typing
            .storage_blocks
            .insert(node.range(), self.storage_region_name(&region));
        let tyvars = self.cx.tyvars.len();
        if let Some(name) = name {
            self.cx.tyvars.push(TyVar {
                name: name.text(self.text).to_owned(),
                ty: region.clone(),
                kind: Kind::Region,
            });
        }
        let external = self.cx.runtime;
        let calls = self.cx.stage.calls;
        let observed = self.cx.stage.storage.observed.len();
        self.cx
            .regions
            .open_storage
            .push((id, self.cx.locals.len()));
        self.cx.stage.storage.bound.push(region.clone());
        // in a pure context the block runs a raise or a `try` at once
        let local = self.cx.stage.pure.is_some();
        let outer_at_once = mem::take(&mut self.cx.stage.storage.at_once);
        let outer_site = self.cx.stage.site;
        if local
            && let Some(super::effects::Site::Pure {
                name,
                reason,
                arrow,
                ..
            }) = self.sites.get(outer_site).cloned()
        {
            self.sites.push(super::effects::Site::Pure {
                name,
                reason,
                in_mut: true,
                arrow,
            });
            self.cx.stage.site = self.sites.len() - 1;
        }
        // the block provides `mut s` to the rows of its calls, which may
        // only name it once a row variable is solved
        let outer_services = self.cx.stage.services.clone();
        self.cx.stage.services = Type::Row(Row {
            entries: vec![state_entry(region.clone())],
            tail: Some(Box::new(outer_services.clone())),
            ..Row::default()
        });
        let perf_mark = self.cx.performed.len();
        let result = self.block(body, expected);
        let body_performed = self.cx.performed.split_off(perf_mark);
        for (svcs, errs) in body_performed {
            let svcs = without_region_state(&self.store, &svcs, &region);
            self.cx.performed.push((svcs, errs));
        }
        self.cx.stage.services = outer_services;
        self.cx.stage.site = outer_site;
        let at_once = mem::replace(&mut self.cx.stage.storage.at_once, outer_at_once);
        if at_once && local {
            self.typing.storage_at_once.insert(node.range());
        } else {
            self.cx.stage.storage.at_once |= at_once;
        }
        self.cx.stage.storage.bound.pop();
        self.cx.regions.open_storage.pop();
        let operations = self.cx.stage.storage.observed.split_off(observed);
        for used in operations {
            if self.store.resolve(&used) != region {
                self.cx.stage.storage.observed.push(used);
            }
        }
        self.cx.runtime = external
            || self.cx.stage.calls != calls
            || self.cx.stage.storage.observed.len() > observed;
        self.cx.tyvars.truncate(tyvars);
        self.store.level -= 1;
        self.grow();
        if let Err(escaped) = self.store.leave(&result) {
            let at = body
                .nodes()
                .last()
                .map_or_else(|| self.span(body), |value| self.span(value));
            self.region_escape(escaped, "the returned value holds a local region", at);
        }
        let errors = self.cx.stage.errors.clone();
        if let Err(escaped) = self.store.leave(&errors) {
            let at = self.span(body);
            self.region_escape(
                escaped,
                "an error leaving the block holds a local region",
                at,
            );
        }
        self.note_value(node.range(), &result);
        result
    }

    /// A stateful RHS observes or allocates storage, so its value is
    /// monomorphic even when the enclosing function discharges the region.
    pub(super) fn observe_storage(&mut self, region: &Type) {
        self.cx.runtime = true;
        self.cx.performed.push((
            Type::Row(Row::closed(vec![state_entry(region.clone())])),
            Type::empty_row(),
        ));
        if !self.cx.regions.open_storage.is_empty() {
            self.cx.stage.storage.observed.push(region.clone());
        }
    }

    pub(super) fn require_local(&mut self, region: &Type, span: Span) {
        self.observe_storage(region);
        let needed = self.store.resolve(region);
        if self
            .cx
            .stage
            .storage
            .bound
            .iter()
            .any(|bound| self.store.resolve(bound) == needed)
            || self.frozen_step(&needed, span)
        {
            return;
        }
        if matches!(needed, Type::Meta(_))
            && let Some(innermost) = self.cx.stage.storage.bound.last().cloned()
        {
            self.expect(&needed, &innermost, span);
            return;
        }
        if self.cx.stage.storage.infer && !self.cx.stage.runtime {
            if let Some(previous) = self.cx.stage.storage.required.as_deref().cloned() {
                self.expect(&needed, &previous, span);
            } else {
                self.cx.stage.storage.required = Some(Box::new(needed));
            }
            return;
        }
        // a function whose row is still open, as a callback of a row
        // variable, needs `mut s` in that row
        if self.cx.stage.pure.is_none() && self.open_row(&self.cx.stage.services) {
            let state = Type::Row(Row::closed(vec![state_entry(needed)]));
            let (bound, site) = (self.cx.stage.services.clone(), self.cx.stage.site);
            self.sub_row(&state, &bound, site, span, false);
            return;
        }
        if self.shared_write(&needed, span) {
            return;
        }
        let name = self.show_exact(&needed);
        self.error(codes::E001, span, format!("this operation requires local state in region `{name}`; enclose it in its `mut` block or declare `->{{mut {name}}}`"));
    }

    pub(super) fn storage_shape(&self, ty: &Type) -> Option<StorageShape> {
        let bare = self.borrowed_whnf(ty);
        if let Type::App { head, arg: record } = bare.as_ref() {
            if let Type::App {
                head: local,
                arg: region,
            } = head.as_ref()
                && local.is_lang(Lang::LocalStorage)
                && let Type::Record(row) = self.whnf(record)
            {
                return Some(StorageShape {
                    owner: ShapeOwner::Local((**region).clone()),
                    row,
                });
            }
            if head.is_lang(Lang::OwnedStorage)
                && let Type::Record(row) = self.whnf(record)
            {
                return Some(StorageShape {
                    owner: ShapeOwner::Exclusive,
                    row,
                });
            }
        }
        if let Type::Record(row) = bare.as_ref()
            && row
                .entries
                .iter()
                .any(|(_, ty)| slot_parts(ty).0 != FieldMode::Plain)
        {
            return Some(StorageShape {
                owner: ShapeOwner::Confined,
                row: row.clone(),
            });
        }
        None
    }

    pub(super) fn report_field_mode(
        &mut self,
        label: &str,
        actual: FieldMode,
        expected: FieldMode,
        head: &str,
        span: Span,
    ) {
        self.error_help(codes::T003, span, head, false, |_| {
            format!(
                "field `{label}` requires {} access, but it is {}",
                mode_name(expected),
                mode_name(actual),
            )
        });
    }

    pub(super) fn resolve_storage_owner(
        &mut self,
        shape: &StorageShape,
        at: Span,
        effect: Option<SealedEffect>,
    ) -> StorageOwner {
        match &shape.owner {
            ShapeOwner::Local(region) => {
                if effect.is_some() {
                    self.require_local(region, at);
                }
                let entry = (range(at), RegionName::Owner(region.clone()));
                self.cx.region_names.push(entry);
                StorageOwner::Local(self.storage_region_name(region))
            }
            ShapeOwner::Confined => {
                if let Some(level) = effect {
                    let services = level.row();
                    let empty = Type::empty_row();
                    self.perform(&services, &empty, at);
                }
                StorageOwner::Confined
            }
            ShapeOwner::Exclusive => {
                if let Some(level) = effect {
                    let services = level.row();
                    let empty = Type::empty_row();
                    self.perform(&services, &empty, at);
                }
                StorageOwner::Exclusive
            }
        }
    }

    fn storage_operation(&mut self, shape: &StorageShape, at: Span, effect: Option<SealedEffect>) {
        let owner = self.resolve_storage_owner(shape, at, effect);
        self.typing.storage_accesses.insert(range(at), owner);
    }

    pub(super) fn check_storage_literal(&mut self, node: &Node, expected: &Type) -> bool {
        let Some(shape) = self.storage_shape(expected) else {
            return false;
        };
        if node.nodes().any(|n| n.kind == K::RecordSpread) {
            self.check_storage_spread(node, expected);
            return true;
        }
        let at = self.span(node);
        self.storage_operation(&shape, at, Some(SealedEffect::Alloc));
        if shape.owner == ShapeOwner::Exclusive {
            let fields: Vec<&Node> = node.nodes().collect();
            self.check_exclusive_fields(&shape.row, &fields, at);
        }
        let region = shape.region().cloned();
        let row = Row {
            entries: shape
                .row
                .entries
                .iter()
                .map(|(field, ty)| (field.clone(), slot_parts(ty).1.clone()))
                .collect(),
            ..shape.row
        };
        let literal = self.record(node, Some(&row));
        if self.expect(&literal, &Type::Record(row), at) {
            self.check_storage_store(&literal, region.as_ref(), at);
        }
        self.note_value(node.range(), expected);
        true
    }

    pub(super) fn read_storage_field(
        &mut self,
        shape: &StorageShape,
        label: &str,
        at: Span,
        label_span: Span,
        pure_accessor: bool,
    ) -> Type {
        let Some(slot) = shape.row.get(label) else {
            self.error(
                codes::T003,
                label_span,
                format!("storage record has no field `{label}`"),
            );
            return Type::Error;
        };
        let (mode, ty) = slot_parts(slot);
        if pure_accessor && mode != FieldMode::Plain {
            self.error(
                codes::T003,
                label_span,
                format!(
                    "field `{label}` requires immutable access, but it is {}",
                    mode_name(mode)
                ),
            );
            return Type::Error;
        }
        if mode == FieldMode::Atomic {
            self.error(
                codes::T003,
                label_span,
                format!("field `{label}` is atomic; ordinary field access requires immutable or mutable access (use an atomic load)"),
            );
            return Type::Error;
        }
        let mutable = mode == FieldMode::Mutable && !self.shared_read(shape.region());
        self.storage_operation(shape, at, mutable.then_some(SealedEffect::State));
        let value = self.instantiate(ty, at);
        self.ownership_read_storage_field(label, &value, label_span);
        // a lent path goes into its loan alone, which gives nothing of it back
        if self.reads_lent_path(label_span) {
            return value;
        }
        // An alias may have stored a value in this field. Its abstract payload
        // can still reach the cell's region, even after a later projection.
        self.retain_storage(&value, shape.region())
    }

    pub(super) fn write_storage_field(
        &mut self,
        assignment: &Node,
        target: &Node,
        value: Option<&Node>,
        compound: Option<(K, &'static str)>,
    ) {
        let Some(receiver) = target.nodes().next() else {
            return;
        };
        let Some(label) = target.child_tokens().find(|t| t.kind == K::Ident) else {
            return;
        };
        let name = label.text(self.text);
        let at = self.token_span(label);
        let ty = self.infer_field_receiver(receiver);
        if matches!(self.store.resolve(&ty), Type::Error) {
            return;
        }
        let Some(shape) = self.storage_shape(&ty) else {
            if let Type::Record(row) = self.whnf(&ty) {
                if row.get(name).is_some() {
                    self.error(
                        codes::T069,
                        at,
                        format!("field `{name}` is immutable; assignment requires mutable access"),
                    );
                } else {
                    self.error(codes::T003, at, format!("record has no field `{name}`"));
                }
            } else {
                self.error(
                    codes::T069,
                    at,
                    format!("assignment requires a mutable field `{name}`"),
                );
            }
            return;
        };
        let Some(field) = shape.row.get(name) else {
            self.error(
                codes::T003,
                at,
                format!("storage record has no field `{name}`"),
            );
            return;
        };
        let (mode, field) = slot_parts(field);
        if mode != FieldMode::Mutable {
            let message = if mode == FieldMode::Atomic {
                if compound.is_some() {
                    "is atomic; compound assignment is not atomic (use an explicit atomic operation)"
                } else {
                    "is atomic; assignment requires mutable access (use an atomic store)"
                }
            } else {
                "is immutable; assignment requires mutable access"
            };
            self.error(codes::T069, at, format!("field `{name}` {message}"));
            return;
        }
        self.storage_operation(&shape, self.span(assignment), Some(SealedEffect::State));
        if let Some((base_op, op_str)) = compound {
            self.ownership_read_storage_field(name, field, at);
            self.note_ir_value(target.range(), field);
            self.record_compound_operator(assignment, field, base_op, op_str);
        }
        self.ownership_discard_type(
            field,
            at,
            super::ownership::DiscardReason::OverwriteStorageField,
        );
        if let Some(value) = value {
            let since = self.diagnostics.len();
            let actual = self.check_value(value, field);
            if self.diagnostics[since..]
                .iter()
                .all(|d| d.code != codes::G002)
            {
                self.check_storage_store(&actual, shape.region(), self.span(value));
            }
        }
    }
}
