//! Generative state regions and the modes of structural record slots.
//!
//! The private constructors cannot be named by a Flick program. Keeping the
//! payload in the ordinary type tree makes substitution, row unification and
//! interface publication preserve each field's mode and each arrow's region.

use crate::diagnostics::codes;
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::fields::FieldMode;
use crate::syntax::kind::SyntaxKind as K;
use flick_ir::StorageOwner;

use super::Checker;
use super::effects::sealed::SealedEffect;
use super::lang::Lang;
use super::ty::{Row, Type};
use super::typing::range;

mod access;
mod block;
mod exclusive;
mod fix;
#[cfg(test)]
mod fix_tests;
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
    /// Calls performed in a pure/local stage whose `at_once` requirement is
    /// deferred until `@pure_impl` and widened-from-pure rows settle.
    pub pending_at_once: Vec<super::typing::AtOnceSite>,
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

/// The type of a field without its mode, for the editor.
#[cfg(feature = "ide")]
pub(crate) fn field_payload(ty: &Type) -> &Type {
    slot_parts(ty).1
}

/// The record whose storage `ty` owns: `r` of `Local s r` and `Owned r`.
#[cfg(feature = "ide")]
pub(crate) fn stored_record(ty: &Type) -> Option<&Type> {
    let Type::App { head, arg } = ty else {
        return None;
    };
    let local = matches!(head.as_ref(), Type::App { head, .. } if head.is_lang(Lang::LocalStorage));
    (local || head.is_lang(Lang::OwnedStorage)).then_some(arg)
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
    /// The block that made `region`. The region of a callback's parameter is
    /// made by its caller, so it has none here.
    pub(super) fn storage_block(&self, region: u32) -> Option<Span> {
        let regions = &self.cx.regions;
        if regions.callback_regions.contains(&region) {
            return None;
        }
        let mut blocks = regions.storage_blocks.iter();
        blocks.find(|(id, _)| *id == region).map(|(_, at)| *at)
    }

    /// Fresh block skolems use their binder position even for nested, identically
    /// named blocks. Signature regions retain their quantified name.
    pub(super) fn storage_region_name(&self, region: &Type) -> String {
        if let Type::Skolem(id) = self.store.resolve(region)
            && let Some(name) = self.typing.borrow_regions.get(&id)
        {
            return name.clone();
        }
        #[cfg(not(slim))]
        if let Type::Skolem(id) = self.store.resolve(region)
            && let Some(key) = self.typing.scope_skolems.get(&id)
            && let Some(name) = self.typing.storage_blocks.get(key)
        {
            return name.clone();
        }
        match self.store.resolve(region) {
            Type::Skolem(s) => self.storage_block(s).map_or_else(
                || self.store.skolem_name(s).to_owned(),
                |span| format!("mut@{}", span.start),
            ),
            other => self.show_exact(&other),
        }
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
}
