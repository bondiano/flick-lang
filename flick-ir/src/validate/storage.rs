//! Validate operations against the checked layout and region evidence at the IR boundary.

use std::collections::BTreeSet;

use super::Validator;
use crate::storage::StorageLayout;
use crate::storage::local_region;
use crate::{
    AtomicAccess, Expr, ExprKind, IrType, Lang, Stage, StorageExpr, StorageFieldMode, StorageOp,
    StorageOwner, TypeRef,
};

impl Validator<'_> {
    pub(super) fn check_storage(
        &mut self,
        expr: &Expr,
        storage: &StorageExpr,
        lambda_entry: bool,
        param_regions: &[String],
    ) {
        if let Err(problem) = storage.validate_memory() {
            self.storage_problem(problem);
        }
        let op = &storage.op;
        let args = &storage.operands;
        if args.len() != op.arity() {
            self.storage_problem(&format!(
                "{op:?} needs {} operands, got {}",
                op.arity(),
                args.len()
            ));
            return;
        }
        let result = expr.ty.as_ref();
        match op {
            StorageOp::Region { region } | StorageOp::RegionParam { region } => {
                let parameter = matches!(op, StorageOp::RegionParam { .. });
                self.storage_region(region, parameter, lambda_entry, param_regions, args, result);
            }
            StorageOp::Borrow { region } => {
                if region.is_empty() || self.storage_regions.contains(region) {
                    self.storage_problem("region binder is empty or reuses a live region identity");
                }
                self.expr(&args[0]);
                self.storage_regions.push(region.clone());
                self.expr(&args[1]);
                self.storage_regions.pop();
                self.storage_borrow(region, args, result);
            }
            _ => {
                for arg in args {
                    self.expr(arg);
                }
                match op {
                    StorageOp::Alloc { owner, labels } => {
                        self.storage_alloc(owner, labels, args, result);
                    }
                    StorageOp::Load { owner, field }
                    | StorageOp::Store { owner, field }
                    | StorageOp::Atomic { owner, field, .. } => {
                        self.storage_access(op, owner, field, args, result);
                    }
                    StorageOp::Transfer => self.storage_transfer(args, result),
                    StorageOp::ArrayMake { owner }
                    | StorageOp::ArrayFromList { owner }
                    | StorageOp::ArrayLoad { owner }
                    | StorageOp::ArrayStore { owner }
                    | StorageOp::ArrayToList { owner }
                    | StorageOp::SlotLoad { owner }
                    | StorageOp::SlotStore { owner }
                    | StorageOp::SlotToList { owner }
                    | StorageOp::StackBufferLoad { owner }
                    | StorageOp::StackBufferStore { owner }
                    | StorageOp::StackBufferCopyOut { owner }
                    | StorageOp::StackBufferAddr { owner } => self.storage_array_owner(owner),
                    StorageOp::StackBufferMake {
                        owner,
                        elem_width,
                        align,
                        count,
                    } => self.storage_stack_buffer_make(owner, *elem_width, *align, *count),
                    StorageOp::ArrayLength
                    | StorageOp::SlotLength
                    | StorageOp::StackBufferLength => {}
                    StorageOp::AtOnce => {
                        if let Some(ty) = self.effective_expr_type(&args[0]) {
                            self.storage_result(&ty, result);
                        }
                    }
                    StorageOp::Borrow { .. }
                    | StorageOp::Region { .. }
                    | StorageOp::RegionParam { .. } => unreachable!(),
                }
            }
        }
    }

    fn storage_region(
        &mut self,
        region: &str,
        parameter: bool,
        lambda_entry: bool,
        param_regions: &[String],
        args: &[Expr],
        result: Option<&TypeRef>,
    ) {
        if region.is_empty() || self.storage_regions.iter().any(|r| r == region) {
            self.storage_problem("region binder is empty or reuses a live region identity");
        }
        let allowed_param = lambda_entry || param_regions.iter().any(|r| r == region);
        if parameter && !allowed_param {
            self.storage_problem("region parameter outside a local-state function entry");
        }
        self.storage_regions.push(region.to_owned());
        self.storage_lambda_entry = parameter && lambda_entry;
        if parameter && !lambda_entry {
            self.storage_param_regions = param_regions.to_vec();
        }
        self.expr(&args[0]);
        self.storage_regions.pop();
        let body = self.effective_expr_type(&args[0]);
        if let (Some(out), Some(body)) = (result, &body) {
            self.expect_agree(out, body, "storage region result");
        }
        if result.is_none() && body.is_none() {
            self.storage_problem("missing storage region result type");
        }
        if !parameter
            && result
                .or(body.as_ref())
                .is_some_and(|ty| mentions_region(ty, region))
        {
            self.storage_problem("fresh region escapes in the result type");
        }
    }

    /// A buffer pool lease's loan, which `storage_borrow` takes first: a
    /// `Lease m a` lends a `Slot a` of the same elements, under the loan's
    /// fresh region, to a synchronous callback whose result holds no slot.
    /// Lowering erases regions from both types, so the checker alone sees
    /// a slot hidden behind a region variable. `false` when the receiver is
    /// no lease.
    fn lease_borrow(&mut self, region: &str, args: &[Expr], result: Option<&TypeRef>) -> bool {
        let source = self.effective_expr_type(&args[0]);
        let Some(lease) = source
            .as_deref()
            .and_then(|ty| self.types.pool_type(ty, "Lease"))
        else {
            return false;
        };
        let callback = self.effective_expr_type(&args[1]);
        let callback_ty = callback.as_deref().map(|ty| {
            self.types
                .is_lang_named(ty, Lang::Once)
                .and_then(|args| args.first().map(|inner| &**inner))
                .unwrap_or(ty)
        });
        let Some(IrType::Fun {
            stage: Stage::Sync | Stage::Pure,
            param,
            result: out,
        }) = callback_ty
        else {
            self.storage_problem("borrow requires a synchronous loan callback");
            return true;
        };
        let slot = self.types.pool_type(param, "Slot");
        let lends_the_slot = matches!((slot, lease), (Some([a]), [_, held]) if a == held);
        if !lends_the_slot
            || region.is_empty()
            || self.storage_regions.iter().any(|r| r == region)
            || self.mentions_slot(out)
        {
            self.storage_problem("borrow requires a fresh, nonescaping loan of the lease's slot");
        }
        self.storage_result(out, result);
        true
    }

    fn mentions_slot(&self, ty: &IrType) -> bool {
        if self.types.pool_type(ty, "Slot").is_some() {
            return true;
        }
        let mut found = false;
        ty.each_child(&mut |t| found |= self.mentions_slot(t));
        found
    }

    fn storage_transfer(&mut self, args: &[Expr], result: Option<&TypeRef>) {
        let ty = self.effective_expr_type(&args[0]);
        if ty
            .as_deref()
            .and_then(StorageLayout::from_type)
            .is_none_or(|layout| layout.owner != StorageOwner::Exclusive)
        {
            self.storage_problem("transfer requires exclusive ownership evidence");
        }
        if let Some(ty) = ty {
            self.storage_result(&ty, result);
        }
    }

    fn storage_borrow(&mut self, region: &str, args: &[Expr], result: Option<&TypeRef>) {
        if self.lease_borrow(region, args, result) {
            return;
        }
        let source = self.effective_expr_type(&args[0]);
        let Some(source) = source.as_deref().and_then(StorageLayout::from_type) else {
            self.storage_problem("borrow requires an exclusive storage receiver");
            return;
        };
        let callback = self.effective_expr_type(&args[1]);
        let callback_ty = callback.as_deref().map(|ty| {
            self.types
                .is_lang_named(ty, Lang::Once)
                .and_then(|args| args.first().map(|inner| &**inner))
                .unwrap_or(ty)
        });
        let Some(IrType::Fun {
            stage: Stage::Sync | Stage::Pure,
            param,
            result: out,
        }) = callback_ty
        else {
            self.storage_problem("borrow requires a synchronous loan callback");
            return;
        };
        if source.owner != StorageOwner::Exclusive
            || region.is_empty()
            || self.storage_regions.iter().any(|r| r == region)
            || !StorageLayout::from_type(param).is_some_and(|p| {
                p.owner == StorageOwner::Local(region.into())
                    && p.fields == source.fields
                    && p.tail == source.tail
            })
            || mentions_region(out, region)
        {
            self.storage_problem("borrow requires exclusive ownership and a fresh, nonescaping loan of the same layout");
        }
        self.storage_result(out, result);
    }

    /// An array operation of a local region needs that region live.
    fn storage_array_owner(&mut self, owner: &StorageOwner) {
        if let StorageOwner::Local(region) = owner
            && !self.storage_regions.contains(region)
        {
            self.storage_problem(&format!("local region '{region}' is not in scope"));
        }
    }

    fn storage_stack_buffer_make(
        &mut self,
        owner: &StorageOwner,
        elem_width: u8,
        align: u32,
        count: u32,
    ) {
        self.storage_array_owner(owner);
        if !matches!(elem_width, 1 | 2 | 4 | 8) {
            self.storage_problem("stack buffer element width must be 1, 2, 4 or 8");
        }
        if !align.is_power_of_two() || align < u32::from(elem_width) || align > 4096 {
            self.storage_problem(
                "stack buffer alignment must be a power of two between element width and 4096",
            );
        }
        if count.checked_mul(u32::from(elem_width)).is_none() {
            self.storage_problem("stack buffer byte size overflows 32 bits");
        }
    }

    fn storage_owner(&mut self, expected: &StorageOwner, actual: &StorageOwner) {
        if actual != expected {
            self.storage_problem("operation owner disagrees with handle ownership evidence");
        }
        if let StorageOwner::Local(region) = expected
            && !self.storage_regions.contains(region)
        {
            self.storage_problem(&format!("local region '{region}' is not in scope"));
        }
    }

    fn storage_alloc(
        &mut self,
        owner: &StorageOwner,
        labels: &[String],
        args: &[Expr],
        result: Option<&TypeRef>,
    ) {
        let Some(layout) = result.and_then(|ty| StorageLayout::from_type(ty)) else {
            self.storage_problem("allocation requires an annotated storage handle result");
            return;
        };
        if layout.tail.is_some() {
            self.storage_problem("allocation requires a closed storage layout");
            return;
        }
        self.storage_owner(owner, &layout.owner);
        if labels.len() != layout.fields.len()
            || labels.iter().collect::<BTreeSet<_>>().len() != labels.len()
        {
            self.storage_problem("allocation requires one initializer per declared slot");
        }
        for (label, arg) in labels.iter().zip(args) {
            if let Some((mode, ty)) = layout.slot(label) {
                if mode == StorageFieldMode::Mutable && *owner == StorageOwner::Shared {
                    self.storage_problem(
                        "shared allocation contains an unsynchronized mutable slot",
                    );
                }
                self.storage_operand(ty, arg, label);
            } else {
                self.storage_problem(&format!("unknown allocation slot '{label}'"));
            }
        }
    }

    fn storage_access(
        &mut self,
        op: &StorageOp,
        owner: &StorageOwner,
        label: &str,
        args: &[Expr],
        result: Option<&TypeRef>,
    ) {
        let receiver = &args[0];
        let ty = self.effective_expr_type(receiver);
        let Some(layout) = ty.as_deref().and_then(StorageLayout::from_type) else {
            self.storage_problem("field operation requires a checked storage handle");
            return;
        };
        self.storage_owner(owner, &layout.owner);
        if let ExprKind::Local(name) = &receiver.kind
            && self
                .local_types
                .iter()
                .rev()
                .find(|b| &b.name == name)
                .is_none_or(|b| b.ty.is_none())
        {
            self.storage_problem("storage receiver binder lacks ownership evidence");
        }
        let Some((mode, slot)) = layout.slot(label) else {
            self.storage_problem(&format!("unknown storage slot '{label}'"));
            return;
        };
        let valid_mode = match op {
            StorageOp::Load { .. } => {
                matches!(mode, StorageFieldMode::Mutable | StorageFieldMode::Plain)
            }
            StorageOp::Store { .. } => {
                mode == StorageFieldMode::Mutable && *owner != StorageOwner::Shared
            }
            StorageOp::Atomic { access, .. } => self.atomic_slot_valid(*access, mode, slot),
            _ => unreachable!(),
        };
        if !valid_mode {
            self.storage_problem(&format!("{op:?} cannot access {mode:?} slot '{label}'"));
        }
        let compare_publication = matches!(
            op,
            StorageOp::Atomic {
                access: AtomicAccess::ComparePublish { .. },
                ..
            }
        );
        if compare_publication {
            let witness = crate::TypeInterner::new().storage_publication(slot.clone());
            self.storage_operand(&witness, &args[1], "publication identity");
        }
        for arg in &args[if compare_publication { 2 } else { 1 }..] {
            self.storage_operand(slot, arg, label);
        }
        match op {
            StorageOp::Store { .. }
            | StorageOp::Atomic {
                access: AtomicAccess::Store(_) | AtomicAccess::Publish(_),
                ..
            } => {
                if !result.is_some_and(|t| self.types.is_lang_con(t, Lang::Unit)) {
                    self.storage_problem("store result requires Unit");
                }
            }
            StorageOp::Atomic {
                access: AtomicAccess::CompareExchange { .. } | AtomicAccess::ComparePublish { .. },
                ..
            } => {
                if !result.is_some_and(|t| self.types.is_lang_con(t, Lang::Bool)) {
                    self.storage_problem("atomic compare-exchange result requires Bool");
                }
            }
            StorageOp::Atomic {
                access: AtomicAccess::Observe(_),
                ..
            } => {
                let witness = crate::TypeInterner::new().storage_publication(slot.clone());
                self.storage_result(&witness, result);
            }
            _ => self.storage_result(slot, result),
        }
    }

    fn atomic_slot_valid(
        &mut self,
        access: AtomicAccess,
        mode: StorageFieldMode,
        slot: &TypeRef,
    ) -> bool {
        if !access.valid_order() {
            self.storage_problem("memory order is invalid for this atomic operation");
        }
        if matches!(access, AtomicAccess::FetchAdd(_))
            && ![
                Lang::Int,
                Lang::Int8,
                Lang::Int16,
                Lang::Int64,
                Lang::UInt8,
                Lang::UInt16,
                Lang::UInt32,
                Lang::UInt64,
            ]
            .iter()
            .any(|&role| self.types.is_lang_con(slot, role))
        {
            self.storage_problem("atomic fetch-add requires a supported integer slot");
        }
        match access {
            AtomicAccess::Observe(_)
            | AtomicAccess::Publish(_)
            | AtomicAccess::ComparePublish { .. } => mode == StorageFieldMode::Publication,
            _ => mode == StorageFieldMode::Atomic,
        }
    }

    fn storage_operand(&mut self, expected: &TypeRef, expr: &Expr, label: &str) {
        if let Some(ty) = self.effective_expr_type(expr) {
            self.expect_agree(expected, &ty, &format!("storage slot '{label}'"));
        } else {
            self.storage_problem(&format!(
                "missing type evidence for operand of slot '{label}'"
            ));
        }
    }

    fn storage_result(&mut self, expected: &TypeRef, actual: Option<&TypeRef>) {
        if let Some(actual) = actual {
            self.expect_agree(expected, actual, "storage result");
        } else {
            self.storage_problem("missing storage result type");
        }
    }

    fn storage_problem(&mut self, text: &str) {
        self.problems
            .push(format!("'{}' storage: {text}", self.module));
    }
}

pub(super) fn collect_local_regions(ty: &IrType, out: &mut Vec<String>) {
    if let Some(region) = local_region(ty)
        && !out.iter().any(|r| r == region)
    {
        out.push(region.to_owned());
    }
    ty.each_child(&mut |t| collect_local_regions(t, out));
}

fn mentions_region(ty: &IrType, region: &str) -> bool {
    if local_region(ty) == Some(region) {
        return true;
    }
    let mut found = false;
    ty.each_child(&mut |t| found |= mentions_region(t, region));
    found
}
