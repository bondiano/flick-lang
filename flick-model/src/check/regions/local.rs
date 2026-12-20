//! Local storage blocks (`mut { ... }`) and bounded callback borrows
//! (`borrow_owned` / `borrow_read`): fresh lexical region, discharged state
//! obligations, and escape checks.

use super::super::expr::mono;
use super::super::generalize::Inst;
use super::super::{Check, Checker, error};
use crate::syntax::{Const, Head, Name, Storage, StorageOwner, Term};
use crate::types::{Row, Stage, Type, Var};

impl Checker<'_> {
    pub(in crate::check) fn mut_block(
        &mut self,
        name: &Name,
        body: &Term,
        expected_package: Option<&Type>,
    ) -> Check<Type> {
        self.level += 1;
        self.rigid += 1;
        let s: Name = format!("{name}#{}", self.rigid).into();
        let region = Type::Var(Var::Named(s.clone()));
        self.regions.kinds.insert(Var::Named(s.clone()));
        self.regions
            .scopes
            .insert(s.clone(), (self.level, self.regions.nest.last().cloned()));
        self.local_blocks.push((region.clone(), 0, false));
        self.tyvars.push((name.clone(), Inst::Type(region)));
        // An erased dictionary or module is a record. Retain the actual
        // footprint for the escape test and check its public packing contract.
        let checked = self.own_stage(body, None).and_then(|inferred| {
            if let Some(expected) = expected_package {
                self.own_stage(body, Some(expected))?;
            }
            Ok(inferred)
        });
        self.tyvars.pop();
        let raw = self.local_blocks.pop().is_some_and(|(_, _, raw)| raw);
        self.level -= 1;
        let (t, stage) = checked?;
        self.grow_holds()?;
        let pure = matches!(self.stage_bound, None | Some(Stage::Pure));
        let stage = self.discharge_block(&stage, &s, pure && !raw)?;
        // a runtime step of its own keeps the block a runtime step, though a
        // `try` around it handled every error of the local code beside it
        let stage = if raw && stage == Stage::Pure {
            Stage::Runtime(Row::none(), Row::none())
        } else {
            stage
        };
        let result = Type::fun(Type::con("Prelude", "Unit"), stage.clone(), t.clone());
        if self.free_regions(&result).contains(&s) {
            return error("Storage", format!("region `{name}` leaves its local block"));
        }
        self.lower(&result, self.level);
        self.perform(&stage)?;
        Ok(t)
    }

    /// A callback loan of `cell` in the region named `name`.
    pub(in crate::check) fn loan(
        &mut self,
        name: &Name,
        exclusive: bool,
        cell: &Term,
        callback: &Term,
    ) -> Check<Type> {
        let (receiver, frozen) = self.lent_receiver(cell, exclusive)?;
        if let Some(index) = frozen {
            self.frozen_blocks.push(index);
        }
        let result = self.borrow_block(name, exclusive, &receiver, callback);
        if frozen.is_some() {
            self.frozen_blocks.pop();
        }
        result
    }

    /// The receiver of a loan, and the block it freezes. A field of a view,
    /// `lo.inner`, is lent in place: its value goes into the loan alone, and
    /// an exclusive loan of it steps the view's region, whose block stays
    /// frozen until the callback returns.
    fn lent_receiver(&mut self, cell: &Term, exclusive: bool) -> Check<(Type, Option<usize>)> {
        let receiver = self.infer(cell)?;
        let Term::App(load, _) = cell else {
            return Ok((receiver, None));
        };
        let Term::Apply(
            Head::Const(Const::Storage(Storage::Load(StorageOwner::Local(s), _))),
            given,
        ) = &**load
        else {
            return Ok((receiver, None));
        };
        if !given.is_empty() {
            return Ok((receiver, None));
        }
        let receiver = match receiver {
            Type::Captured(inner, _) => (*inner).clone(),
            other => other,
        };
        if !exclusive {
            return Ok((receiver, None));
        }
        let region = self.storage_region(s)?;
        self.local_step(region.clone())?;
        let region = self.resolve(&region);
        let frozen = (self.local_blocks.iter()).rposition(|(t, _, _)| self.resolve(t) == region);
        Ok((receiver, frozen))
    }

    fn borrow_block(
        &mut self,
        name: &Name,
        exclusive: bool,
        receiver: &Type,
        callback: &Term,
    ) -> Check<Type> {
        let lease = self.leased_slot(receiver);
        let row = self.fresh();
        if lease.is_none() {
            self.unify(
                receiver,
                &Type::app(Type::con("Prelude", "Owned"), row.clone()),
            )?;
        }
        self.level += 1;
        self.rigid += 1;
        let s: Name = format!("{name}#{}", self.rigid).into();
        let region = Type::Var(Var::Named(s.clone()));
        self.regions.kinds.insert(Var::Named(s.clone()));
        self.regions
            .scopes
            .insert(s.clone(), (self.level, self.regions.nest.last().cloned()));
        if !exclusive {
            self.shared_loans.push(self.local_blocks.len());
        }
        self.local_blocks.push((region.clone(), 0, false));
        self.tyvars.push((name.clone(), Inst::Type(region.clone())));
        let loan = match lease {
            Some((n, a)) => Type::app(
                Type::app(Type::app(Type::con("BufferPool", "Slot"), region), n),
                a,
            ),
            None => Type::app(Type::app(Type::con("Prelude", "Local"), region), row),
        };
        let checked = if let Term::Lam(x, body) = callback {
            self.locals.push((x.clone(), mono(loan)));
            let res = self.own_stage(body, None);
            self.locals.pop();
            res
        } else {
            let loan_var: Name = format!("$loan#{}", self.rigid).into();
            self.locals.push((loan_var.clone(), mono(loan)));
            let res = self.own_stage(&Term::app(callback.clone(), Term::Var(loan_var)), None);
            self.locals.pop();
            res
        };
        self.tyvars.pop();
        if !exclusive {
            self.shared_loans.pop();
        }
        let raw = self.local_blocks.pop().is_some_and(|(_, _, raw)| raw);
        self.level -= 1;
        let (t, stage) = checked?;
        self.grow_holds()?;
        let pure = matches!(self.stage_bound, None | Some(Stage::Pure));
        let stage = self.discharge_block(&stage, &s, pure && !raw)?;
        // a runtime step of its own keeps the block a runtime step, though a
        // `try` around it handled every error of the local code beside it
        let stage = if raw && stage == Stage::Pure {
            Stage::Runtime(Row::none(), Row::none())
        } else {
            stage
        };
        let result = Type::fun(Type::con("Prelude", "Unit"), stage.clone(), t.clone());
        if self.free_regions(&result).contains(&s) {
            return error("Storage", format!("region `{name}` leaves its borrow"));
        }
        self.lower(&result, self.level);
        self.perform(&stage)?;
        Ok(t)
    }

    /// The length and element of a buffer pool lease, `Lease t m n a`, whose
    /// loan lends the slot `Slot u n a` in the loan's region `u`.
    fn leased_slot(&self, receiver: &Type) -> Option<(Type, Type)> {
        let Type::App(head, a) = self.resolve(receiver) else {
            return None;
        };
        let Type::App(head, n) = self.resolve(&head) else {
            return None;
        };
        let Type::App(head, _) = self.resolve(&head) else {
            return None;
        };
        let Type::App(head, _) = self.resolve(&head) else {
            return None;
        };
        (self.resolve(&head) == Type::con("BufferPool", "Lease"))
            .then(|| ((*n).clone(), (*a).clone()))
    }

    /// A step on the region of the local block at `index`. A shared loan's
    /// callback reads the mutable fields of the views around it and changes
    /// nothing older than its loan; its own view gives plain fields alone.
    pub(in crate::check) fn shared_access(&self, index: usize, load: bool) -> Check<()> {
        let Some(&innermost) = self.shared_loans.last() else {
            return Ok(());
        };
        if self.shared_loans.contains(&index) {
            error(
                "Storage",
                "a shared loan's view gives its plain fields alone",
            )
        } else if !load && index < innermost {
            error(
                "Storage",
                "a shared loan's callback changes nothing around it",
            )
        } else {
            Ok(())
        }
    }
}
