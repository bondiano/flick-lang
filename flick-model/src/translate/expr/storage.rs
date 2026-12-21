//! A block and a region parameter take a thunk so the checker sees the binder
//! before the body, even though ordinary model applications are strict.

use super::{Tr, stuck};
use crate::syntax::{Const, Name, Storage, StorageOwner as ModelOwner, Term};
use flick_core::ir::{Expr, ExprKind};
use flick_ir::{
    IrType, Module, OwnershipSite, StorageExpr, StorageFieldMode, StorageOp, StorageOwner,
};
use std::collections::HashSet;

/// The regions of a module's shared (`borrow_read`) loans, which its
/// ownership evidence names: the instruction itself does not say.
pub(in crate::translate) fn shared_loans(module: &Module) -> HashSet<String> {
    let sites = module.exports.ownership_evidence.iter().map(|e| &e.site);
    sites
        .filter_map(|site| match site {
            OwnershipSite::Storage {
                op: StorageOp::Borrow { region },
                read_only: true,
            } => Some(region.clone()),
            _ => None,
        })
        .collect()
}

pub(in crate::translate) fn under_block(region: &str, body: Term) -> Term {
    Term::app(
        Term::konst(Const::Storage(Storage::Block(region.into()))),
        Term::lam("_", body),
    )
}

impl Tr<'_> {
    pub(super) fn storage(&mut self, expr: &StorageExpr, ty: Option<&IrType>) -> Term {
        let owner = |o: &StorageOwner| match o {
            StorageOwner::Local(s) => Some(ModelOwner::Local(Name::from(s.as_str()))),
            StorageOwner::Confined => Some(ModelOwner::Confined),
            StorageOwner::Exclusive => Some(ModelOwner::Exclusive),
            StorageOwner::Shared => None,
        };
        let apply = |s, arg| Term::app(Term::konst(Const::Storage(s)), arg);
        let (op, args) = (&expr.op, expr.operands.as_slice());
        match (op, args) {
            (op, args) if op.is_array() || op.is_slot() => self.local_array(op, args),
            (StorageOp::Region { region } | StorageOp::RegionParam { region }, [body]) => {
                if matches!(op, StorageOp::Region { .. }) {
                    let body = self.with_pure_local(|tr| tr.expr(body));
                    under_block(region, body)
                } else {
                    let body = self.expr(body);
                    apply(
                        Storage::Parameter(region.as_str().into()),
                        Term::lam("_", body),
                    )
                }
            }
            // the model runs every step in place: running at once adds nothing
            (StorageOp::AtOnce, [body]) => self.expr(body),
            (StorageOp::Alloc { owner: o, labels }, values) if labels.len() == values.len() => {
                let Some(o) = owner(o) else {
                    return stuck("non-private storage allocation");
                };
                let Some(IrType::Named { args, .. }) = ty else {
                    return stuck("missing storage layout");
                };
                let Some(record) = args.last() else {
                    return stuck("missing record layout");
                };
                let mut fields = Vec::new();
                let mut initial = Vec::new();
                for (field, value) in labels.iter().zip(values) {
                    let Some(slot) = record.record_field_type(field) else {
                        return stuck("missing slot layout");
                    };
                    let mode = match &**slot {
                        IrType::Named { module, name, .. }
                            if module == "$storage" && name == "MutableSlot" =>
                        {
                            StorageFieldMode::Mutable
                        }
                        IrType::Named { module, name, .. }
                            if module == "$storage" && name == "AtomicSlot" =>
                        {
                            StorageFieldMode::Atomic
                        }
                        IrType::Named { module, name, .. }
                            if module == "$storage" && name == "PublicationSlot" =>
                        {
                            StorageFieldMode::Publication
                        }
                        _ => StorageFieldMode::Plain,
                    };
                    fields.push((Name::from(field.as_str()), mode));
                    initial.push((Name::from(field.as_str()), self.expr(value)));
                }
                apply(
                    Storage::Alloc(o, fields.into()),
                    Term::Record(initial.into()),
                )
            }
            (StorageOp::Load { owner: o, field }, [cell]) => {
                let Some(o) = owner(o) else {
                    return stuck("non-private storage load");
                };
                apply(Storage::Load(o, field.as_str().into()), self.expr(cell))
            }
            (
                StorageOp::Atomic {
                    owner: o,
                    field,
                    access: flick_ir::AtomicAccess::Load(_),
                },
                [cell],
            ) => {
                let Some(o) = owner(o) else {
                    return stuck("non-private atomic storage load");
                };
                apply(
                    Storage::AtomicLoad(o, field.as_str().into()),
                    self.expr(cell),
                )
            }
            (StorageOp::Borrow { region }, [cell, callback]) => self.borrow(region, cell, callback),
            (StorageOp::Store { owner: o, field }, [cell, value]) => {
                let Some(o) = owner(o) else {
                    return stuck("non-private storage store");
                };
                let store = apply(Storage::Store(o, field.as_str().into()), self.expr(cell));
                Term::app(store, self.expr(value))
            }
            _ => stuck("unsupported storage operation"),
        }
    }

    fn borrow(&mut self, region: &str, cell: &Expr, callback: &Expr) -> Term {
        let exclusive = !self.shared_loans.contains(region);
        let op = Term::konst(Const::Storage(Storage::Borrow(region.into(), exclusive)));
        Term::app(
            Term::app(op, self.expr(cell)),
            self.borrow_callback(callback),
        )
    }

    fn borrow_callback(&mut self, callback: &Expr) -> Term {
        if self.pure_stage
            && let ExprKind::Lambda { params, body } = &callback.kind
            && let [param] = params.as_slice()
        {
            let inner = self.with_pure_local(|tr| tr.expr(body));
            self.param(&param.pat, inner)
        } else {
            self.expr(callback)
        }
    }
}
