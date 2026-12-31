//! Private slots retain their mode on the record type. A block matches
//! state obligations against its fresh region as the body is checked, so an
//! ordinary runtime step with empty rows keeps its stage.

use std::rc::Rc;

use super::{
    Caps, Check, Checker, Name, Path, Row, Stage, Term, Type, Var, error, free_vars, prelude,
};
use crate::check::Inst;
use crate::check::regions::{arg_caps, live_service};
use crate::syntax::{Storage, StorageOwner};
use crate::types::Kind;
use flick_ir::StorageFieldMode;

enum CheckedOwner {
    Local(Box<Type>),
    Confined,
    Exclusive,
}

impl CheckedOwner {
    fn local_region(&self) -> Option<&Type> {
        match self {
            Self::Local(region) => Some(region),
            Self::Confined | Self::Exclusive => None,
        }
    }
}

pub(in crate::check) fn state() -> Path {
    Path::new("$storage", "State")
}

/// Marks a step that, besides its errors, only runs local code: a raise or a
/// local arrow's call once its region is discharged. A `try` that handles
/// its errors leaves nothing of it, while a `->{}` step stays a runtime step.
pub(in crate::check) fn fails() -> Path {
    Path::new("$storage", "Fails")
}

/// A stage that does no more than fail with `errors`.
fn failing(errors: &Row) -> Stage {
    let mut row = Row::none();
    row.elems.insert(fails(), Rc::from([]));
    Stage::Runtime(row, errors.clone())
}

impl Checker<'_> {
    pub(in crate::check) fn storage_steps(&self) -> u64 {
        self.local_blocks.iter().map(|(_, steps, _)| steps).sum()
    }

    pub(in crate::check) fn captured_storage(&self, term: &Term) -> Caps {
        let mut captured = Caps::default();
        for name in free_vars(term) {
            if let Some((_, scheme)) = self.locals.iter().rev().find(|(n, _)| *n == name) {
                let regions = self.free_regions(&scheme.body);
                for (region, _, _) in &self.local_blocks {
                    if let Type::Var(v @ Var::Named(s)) = region
                        && regions.contains(s)
                    {
                        captured.atoms.insert(v.clone());
                    }
                }
            }
        }
        captured
    }

    pub(in crate::check) fn retain_storage(&self, result: Type, contents: &[Type]) -> Type {
        if self.local_blocks.is_empty() || !self.can_hide_storage(&result) {
            return result;
        }
        let visible = self.free_regions(&result);
        let mut captured = Caps::default();
        for t in contents {
            let reaches = self.free_regions(t);
            for (region, _, _) in &self.local_blocks {
                if let Type::Var(v @ Var::Named(name)) = region
                    && reaches.contains(name)
                    && !visible.contains(name)
                {
                    captured.atoms.insert(v.clone());
                }
            }
        }
        Self::qualify_hidden(result, &[captured])
    }

    pub(in crate::check) fn storage_region(&self, name: &Name) -> Check<Type> {
        for (binding, inst) in self.tyvars.iter().rev() {
            if binding == name
                && let Inst::Type(t) = inst
            {
                return Ok(t.clone());
            }
        }
        error("Storage", format!("unbound storage region `{name}`"))
    }

    fn storage_owner(&self, owner: &StorageOwner) -> Check<CheckedOwner> {
        match owner {
            StorageOwner::Local(s) => Ok(CheckedOwner::Local(Box::new(self.storage_region(s)?))),
            StorageOwner::Confined => Ok(CheckedOwner::Confined),
            StorageOwner::Exclusive => Ok(CheckedOwner::Exclusive),
        }
    }

    /// The step of a write to a view in `region`: an exclusive loan of one
    /// of its fields makes it too.
    pub(in crate::check) fn local_step(&mut self, region: Type) -> Check<()> {
        self.storage_effect(&CheckedOwner::Local(Box::new(region)), Row::state())
    }

    fn storage_effect(&mut self, owner: &CheckedOwner, sealed: Row) -> Check<()> {
        self.perform(&Self::storage_stage(owner, sealed))
    }

    /// The step of a load of a mutable field, which a shared loan's
    /// callback may make on the views around it.
    fn storage_load(&mut self, owner: &CheckedOwner, sealed: Row) -> Check<()> {
        self.perform_load(&Self::storage_stage(owner, sealed))
    }

    fn storage_stage(owner: &CheckedOwner, sealed: Row) -> Stage {
        let row = if let Some(region) = owner.local_region() {
            let mut row = Row::none();
            row.elems.insert(state(), Rc::from([region.clone()]));
            row
        } else {
            sealed
        };
        Stage::Runtime(row, Row::none())
    }

    pub(in crate::check) fn discharge_storage(
        &mut self,
        stage: &Stage,
        load: bool,
    ) -> Check<Option<Stage>> {
        let Stage::Runtime(row, errors) = stage else {
            return Ok(None);
        };
        if self.local_blocks.is_empty() || !row.elems.contains_key(&state()) {
            return Ok(None);
        }
        let mut row = self.zonk_row(row);
        let Some([region]) = row.elems.get(&state()).map(AsRef::as_ref) else {
            return Ok(None);
        };
        let active = match self.resolve(region) {
            Type::Var(Var::Meta(m)) => {
                let last = self.local_blocks.len() - 1;
                // a handle from outside the innermost block is not of its
                // region: the step stays on the stage until the handle's is
                // known. A loan judges its steps here.
                let level = self.slots[m as usize].level;
                if self.shared_loans.is_empty()
                    && self.frozen_blocks.is_empty()
                    && self.escapes(&self.local_blocks[last].0, level).is_err()
                {
                    return Ok(None);
                }
                Some(last)
            }
            r => self
                .local_blocks
                .iter()
                .rposition(|(t, _, _)| self.resolve(t) == r),
        };
        let Some(index) = active else { return Ok(None) };
        self.shared_access(index, load)?;
        if self.frozen_blocks.contains(&index) {
            return error("Storage", "a view is frozen while a field of it is lent");
        }
        let active = self.local_blocks[index].0.clone();
        self.unify(region, &active)?;
        self.local_blocks[index].1 += 1;
        row.elems.remove(&state());
        if let Type::Var(Var::Named(s)) = active {
            self.discharge_live(&mut row, &s);
        }
        // what else a local step needs live, its block keeps live: no
        // runtime step is left of it
        if row.vars.is_empty() && row.elems.keys().all(|name| *name == live_service()) {
            row.elems.clear();
        }
        let residual = if row.is_none() && errors.is_none() {
            Stage::Pure
        } else if row.is_none() {
            failing(errors)
        } else {
            Stage::Runtime(row, errors.clone())
        };
        Ok(Some(residual))
    }

    /// The end of the `mut` block of region `s` discharges its `mut s` and
    /// `Live s` that arrived after their steps, when a row variable resolved.
    /// In a pure function a row variable left open holds nothing more.
    pub(in crate::check) fn discharge_block(
        &mut self,
        stage: &Stage,
        s: &Name,
        pure: bool,
    ) -> Check<Stage> {
        let Stage::Runtime(row, errors) = stage else {
            return Ok(Stage::Pure);
        };
        let mut row = self.zonk_row(row);
        let region = Type::Var(Var::Named(s.clone()));
        if let Some([r]) = row.elems.get(&state()).map(AsRef::as_ref)
            && self.resolve(r) == region
        {
            row.elems.remove(&state());
        }
        self.discharge_live(&mut row, s);
        if pure {
            for var in row.vars.clone() {
                if let Var::Meta(m) = var {
                    self.bind_row(m, Row::none())?;
                    row.vars.remove(&var);
                }
            }
            // captures not yet known name no region that must stay live
            if let Some(args) = row.elems.get(&live_service())
                && self.zonk_caps(&arg_caps(&args[0])).atoms.is_empty()
            {
                row.elems.remove(&live_service());
            }
            for var in self.zonk_row(errors).vars {
                if let Var::Meta(m) = var {
                    self.bind_row(m, Row::none())?;
                }
            }
        }
        let errors = self.zonk_row(errors);
        // only local code ran: what is left is its errors
        let only_local = pure && row.vars.is_empty() && row.elems.keys().all(|n| *n == fails());
        Ok(if only_local && errors.is_none() {
            Stage::Pure
        } else if only_local {
            failing(&errors)
        } else {
            Stage::Runtime(row, errors)
        })
    }

    /// A call that only runs local code and fails: a raise, or a function
    /// that passes its row through, called in local code.
    pub(in crate::check) fn only_fails(stage: &Stage) -> Stage {
        match stage {
            Stage::Runtime(row, errors) => {
                let mut row = row.clone();
                row.elems.insert(fails(), Rc::from([]));
                Stage::Runtime(row, errors.clone())
            }
            Stage::Pure => Stage::Pure,
        }
    }

    /// Whether the global `p` is a function each of whose runtime arrows
    /// needs one row variable alone, beside what is live.
    pub(in crate::check) fn row_function(&self, p: &Path) -> bool {
        fn arrows(t: &Type, runtime: &mut bool) -> bool {
            match t {
                Type::Captured(t, _) => arrows(t, runtime),
                Type::Fun(_, Stage::Pure, result) => arrows(result, runtime),
                Type::Fun(_, Stage::Runtime(row, _), result) => {
                    *runtime = true;
                    let live = row.elems.keys().all(|name| *name == live_service());
                    live && row.vars.len() == 1 && arrows(result, runtime)
                }
                _ => true,
            }
        }
        let mut runtime = false;
        self.decls
            .values
            .get(p)
            .is_some_and(|scheme| arrows(&scheme.body, &mut runtime) && runtime)
    }

    /// Whether the code being checked runs local code alone: a `mut` block
    /// of a pure function, or the body of a local arrow.
    pub(in crate::check) fn in_local_stage(&self) -> bool {
        let local_arrow = matches!(&self.stage_bound, Some(Stage::Runtime(row, _))
            if row.elems.len() == 1 && row.elems.contains_key(&state()) && row.vars.is_empty());
        local_arrow
            || (!self.local_blocks.is_empty()
                && matches!(self.stage_bound, None | Some(Stage::Pure)))
    }

    /// Whether the code being checked is local: in a `mut` block, or the body
    /// of a local arrow, whose services are `mut s` alone.
    pub(in crate::check) fn in_local_code(&self) -> bool {
        !self.local_blocks.is_empty()
            || matches!(&self.stage_bound, Some(Stage::Runtime(row, _))
                if row.elems.len() == 1 && row.elems.contains_key(&state()) && row.vars.is_empty())
    }

    /// The stage of a raise in local code, which only fails.
    pub(in crate::check) fn raise_stage(&self, stage: &Stage) -> Stage {
        match stage {
            Stage::Runtime(row, errors) if self.zonk_row(row).is_none() => failing(errors),
            other => other.clone(),
        }
    }

    fn storage_receiver_row(&mut self, owner: &CheckedOwner, handle: &Term) -> Check<Type> {
        let receiver = self.infer(handle)?;
        match owner {
            CheckedOwner::Local(s) => {
                let row = self.fresh();
                self.unify(
                    &receiver,
                    &Type::app(Type::app(prelude("Local"), (**s).clone()), row.clone()),
                )?;
                Ok(row)
            }
            CheckedOwner::Confined => Ok(receiver),
            CheckedOwner::Exclusive => {
                let row = self.fresh();
                self.unify(&receiver, &Type::app(prelude("Owned"), row.clone()))?;
                Ok(row)
            }
        }
    }

    fn storage_atomic_load(
        &mut self,
        owner: &StorageOwner,
        field: &Name,
        handle: &Term,
    ) -> Check<Type> {
        let owner = self.storage_owner(owner)?;
        let row = self.storage_receiver_row(&owner, handle)?;
        let slot = self.field(&row, field)?;
        let Type::App(ctor, value) = self.resolve(&slot) else {
            return error("Storage", "atomic load requires an atomic field");
        };
        if *ctor != Type::con("$storage", "Atomic") {
            return error("Storage", "atomic load requires an atomic field");
        }
        self.storage_load(&owner, Row::state())?;
        let ty = (*value).clone();
        if let CheckedOwner::Local(region) = owner
            && self.can_hide_storage(&ty)
        {
            let caps = self.reach(&region);
            Ok(Self::qualify_hidden(ty, &[caps]))
        } else {
            Ok(ty)
        }
    }

    pub(super) fn storage_application(&mut self, op: &Storage, args: &[&Term]) -> Check<Type> {
        match (op, args) {
            (Storage::Block(s), [Term::Lam(_, body)]) => self.mut_block(s, body, None),
            (Storage::Parameter(s), [Term::Lam(_, body)]) => {
                if let Some(Stage::Runtime(row, _)) = &self.stage_bound
                    && let Some([region]) = row.elems.get(&state()).map(AsRef::as_ref)
                {
                    self.tyvars.push((s.clone(), Inst::Type(region.clone())));
                    let result = self.infer(body);
                    self.tyvars.pop();
                    return result;
                }
                if self.storage_region(s).is_ok() {
                    return self.infer(body);
                }
                // an arrow inferred without a signature: the region is a
                // variable its state steps put on the arrow, and (Let-Gen)
                // quantifies it, so each call supplies the caller's region
                if self.stage_bound.is_none() {
                    let region = self.fresh_inst(&Kind::Region);
                    self.tyvars.push((s.clone(), region));
                    let result = self.infer(body);
                    self.tyvars.pop();
                    return result;
                }
                error("Storage", "a local-state parameter requires a local arrow")
            }
            (Storage::Borrow(name, exclusive), [cell, callback]) => {
                self.loan(name, *exclusive, cell, callback)
            }
            (Storage::Alloc(owner, modes), [value]) => {
                let owner = self.storage_owner(owner)?;
                let initial = self.infer(value)?;
                let Type::Record(mut record) = self.resolve(&initial) else {
                    return error("Storage", "record initializer expected");
                };
                for (field, mode) in modes.iter() {
                    let Some(slot) = record.fields.get_mut(field) else {
                        return error("Storage", "missing field initializer");
                    };
                    let wrapper = match mode {
                        StorageFieldMode::Plain => continue,
                        StorageFieldMode::Mutable => "Mutable",
                        StorageFieldMode::Atomic => "Atomic",
                        StorageFieldMode::Publication => {
                            return error("Storage", "publication slot requires shared storage");
                        }
                    };
                    *slot = Type::app(Type::con("$storage", wrapper), slot.clone());
                }
                self.storage_effect(&owner, Row::alloc())?;
                let record = Type::Record(record);
                if matches!(owner, CheckedOwner::Exclusive) {
                    self.exclusive_payload(&record)?;
                    // what its code captures is known once the holds settle
                    self.owned_forms.push(record.clone());
                }
                Ok(match owner {
                    CheckedOwner::Local(s) => Type::app(Type::app(prelude("Local"), *s), record),
                    CheckedOwner::Confined => record,
                    CheckedOwner::Exclusive => Type::app(prelude("Owned"), record),
                })
            }
            (Storage::AtomicLoad(owner, field), [handle]) => {
                self.storage_atomic_load(owner, field, handle)
            }
            (Storage::Load(owner, field), [handle])
            | (Storage::Store(owner, field), [handle, _]) => {
                let owner = self.storage_owner(owner)?;
                let row = self.storage_receiver_row(&owner, handle)?;
                let slot = self.field(&row, field)?;
                let (mutable, ty) = match self.resolve(&slot) {
                    Type::App(head, value) if *head == Type::con("$storage", "Mutable") => {
                        (true, (*value).clone())
                    }
                    Type::App(head, _) if *head == Type::con("$storage", "Atomic") => {
                        return error("Storage", "ordinary access to an atomic field");
                    }
                    _ => (false, slot),
                };
                if let [_, value] = args {
                    if !mutable {
                        return error("Storage", "assignment to an immutable field");
                    }
                    self.store_private_value(owner.local_region(), value, &ty)?;
                    self.storage_effect(&owner, Row::state())?;
                    Ok(prelude("Unit"))
                } else {
                    if mutable {
                        self.storage_load(&owner, Row::state())?;
                    }
                    if let CheckedOwner::Local(region) = owner
                        && self.can_hide_storage(&ty)
                    {
                        let held = self.reach(&region);
                        Ok(Self::qualify_hidden(ty, &[held]))
                    } else {
                        Ok(ty)
                    }
                }
            }
            _ => error("Storage", "malformed storage operation"),
        }
    }

    /// Exporting into a longer-lived cell is a second way out of a block.
    /// Check the footprint before subsumption can drop a closure qualifier.
    fn store_private_value(
        &mut self,
        owner: Option<&Type>,
        value: &Term,
        expected: &Type,
    ) -> Check<()> {
        if self.local_blocks.is_empty() {
            return self.check(value, expected);
        }
        let polymorphic = matches!(self.resolve(expected), Type::Forall(_));
        let actual = if polymorphic {
            self.check(value, expected)?;
            let captures = self.captured_storage(value);
            Self::qualify_hidden(expected.clone(), &[captures])
        } else {
            self.infer(value)?
        };
        let footprint = self.free_regions(&actual);
        for (active, _, _) in self.local_blocks.iter().rev() {
            if owner.is_some_and(|o| self.resolve(o) == *active) {
                break;
            }
            if let Type::Var(Var::Named(s)) = active
                && footprint.contains(s)
            {
                return error("Storage", "a local value escapes into older storage");
            }
        }
        if polymorphic {
            Ok(())
        } else {
            self.fit(value, &actual, expected)
        }
    }
}
