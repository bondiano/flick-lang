//! Local storage blocks (`mut { ... }`) and bounded callback borrows
//! (`borrow_owned` / `borrow_read`): fresh lexical region, discharged state
//! obligations, and escape checks.

use super::super::expr::mono;
use super::super::generalize::Inst;
use super::super::{Check, Checker, error};
use crate::syntax::{Name, Term};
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

    pub(in crate::check) fn borrow_block(
        &mut self,
        name: &Name,
        exclusive: bool,
        cell: &Term,
        callback: &Term,
    ) -> Check<Type> {
        let receiver = self.infer(cell)?;
        let row = self.fresh();
        self.unify(
            &receiver,
            &Type::app(Type::con("Prelude", "Owned"), row.clone()),
        )?;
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
        let loan = Type::app(Type::app(Type::con("Prelude", "Local"), region), row);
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
