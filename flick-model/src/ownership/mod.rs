//! Executable ownership reference model (`#565`, `OWN-13`), matching
//! `formal/Formal/Ownership.lean` and `docs/formal/ownership.md`.
//!
//! Models source-level `Dup`/`Discard` permissions, path-sensitive usage
//! environments, `Once` callable/task/lazy cardinality, bounded synchronous
//! loans, owned recovery outcomes, and atomic cleanup/cancellation handoff.

use std::collections::BTreeMap;

/// Source-level ownership permission derived from sealed `Dup` and `Discard`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Permission {
    Unrestricted,
    Affine,
    Linear,
}

impl Permission {
    #[must_use]
    pub const fn allows_dup(self) -> bool {
        matches!(self, Self::Unrestricted)
    }

    #[must_use]
    pub const fn allows_discard(self) -> bool {
        matches!(self, Self::Unrestricted | Self::Affine)
    }

    #[must_use]
    pub const fn meet(self, other: Self) -> Self {
        match (self, other) {
            (Self::Linear, _) | (_, Self::Linear) => Self::Linear,
            (Self::Affine, _) | (_, Self::Affine) => Self::Affine,
            (Self::Unrestricted, Self::Unrestricted) => Self::Unrestricted,
        }
    }
}

/// Callable or deferred computation cardinality.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Cardinality {
    Reusable,
    Once,
}

/// Core ownership type in the reference model.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ty {
    Scalar,
    Owner(Permission),
    Pair(Box<Self>, Box<Self>),
    Fun {
        cardinality: Cardinality,
        param: Box<Self>,
        result: Box<Self>,
    },
    Loan {
        region: u32,
        inner: Box<Self>,
    },
}

impl Ty {
    #[must_use]
    pub fn perm(&self) -> Permission {
        match self {
            Self::Scalar
            | Self::Loan { .. }
            | Self::Fun {
                cardinality: Cardinality::Reusable,
                ..
            } => Permission::Unrestricted,
            Self::Owner(p) => *p,
            Self::Pair(a, b) => a.perm().meet(b.perm()),
            Self::Fun {
                cardinality: Cardinality::Once,
                ..
            } => Permission::Linear,
        }
    }

    #[must_use]
    pub fn mentions_loan(&self, region: u32) -> bool {
        match self {
            Self::Scalar | Self::Owner(_) => false,
            Self::Pair(a, b)
            | Self::Fun {
                param: a,
                result: b,
                ..
            } => a.mentions_loan(region) || b.mentions_loan(region),
            Self::Loan { region: r, inner } => *r == region || inner.mentions_loan(region),
        }
    }
}

/// Usage state of a lexical binding.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MoveState {
    Live,
    Moved,
    MaybeMoved,
    Borrowed {
        exclusive: bool,
        region: u32,
    },
    /// An exclusive loan of a field of the binding is live: the binding is
    /// frozen, whatever its permission, until the loan ends.
    Lending {
        region: u32,
    },
}

/// Ownership error reported by the executable model.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OwnershipError {
    UnknownBinding(u32),
    UseAfterMove(u32),
    UseWhileBorrowed(u32),
    ConflictingBorrow(u32),
    LoanEscapesRegion { region: u32 },
    UnconsumedLinear(u32),
    OnceCapturedAsReusable { binding: u32 },
    CannotWidenOnceToReusable,
    UnknownResource(u32),
    ResourceLoaned(u32),
    InvalidAuthority { id: u32, authority: Authority },
    CompetingCleanup(u32),
}

/// Path-sensitive lexical usage environment.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct UsageEnv {
    bindings: BTreeMap<u32, (Ty, MoveState)>,
}

impl UsageEnv {
    pub fn bind(&mut self, id: u32, ty: Ty) {
        self.bindings.insert(id, (ty, MoveState::Live));
    }

    #[must_use]
    pub fn state(&self, id: u32) -> Option<MoveState> {
        self.bindings.get(&id).map(|(_, st)| *st)
    }

    /// Reads or moves binding `id`.
    ///
    /// # Errors
    /// Returns [`OwnershipError`] when `id` is unknown, already moved, or borrowed.
    pub fn use_binding(&mut self, id: u32) -> Result<Ty, OwnershipError> {
        let Some((ty, state)) = self.bindings.get_mut(&id) else {
            return Err(OwnershipError::UnknownBinding(id));
        };
        if let MoveState::Lending { .. } = *state {
            return Err(OwnershipError::UseWhileBorrowed(id));
        }
        if ty.perm().allows_dup() {
            return Ok(ty.clone());
        }
        match *state {
            MoveState::Live => {
                *state = MoveState::Moved;
                Ok(ty.clone())
            }
            MoveState::Moved | MoveState::MaybeMoved => Err(OwnershipError::UseAfterMove(id)),
            MoveState::Borrowed { .. } | MoveState::Lending { .. } => {
                Err(OwnershipError::UseWhileBorrowed(id))
            }
        }
    }

    /// Enters a bounded synchronous borrow on binding `id`, returning its prior state.
    ///
    /// # Errors
    /// Returns [`OwnershipError`] when `id` is moved or has an incompatible active loan.
    pub fn enter_borrow(
        &mut self,
        id: u32,
        exclusive: bool,
        region: u32,
    ) -> Result<(Ty, MoveState), OwnershipError> {
        let Some((ty, state)) = self.bindings.get_mut(&id) else {
            return Err(OwnershipError::UnknownBinding(id));
        };
        let prev = *state;
        match prev {
            MoveState::Live => {
                *state = MoveState::Borrowed { exclusive, region };
                Ok((
                    Ty::Loan {
                        region,
                        inner: Box::new(ty.clone()),
                    },
                    prev,
                ))
            }
            MoveState::Borrowed {
                exclusive: false, ..
            } if !exclusive => {
                *state = MoveState::Borrowed {
                    exclusive: false,
                    region,
                };
                Ok((
                    Ty::Loan {
                        region,
                        inner: Box::new(ty.clone()),
                    },
                    prev,
                ))
            }
            MoveState::Borrowed { .. } | MoveState::Lending { .. } => {
                Err(OwnershipError::ConflictingBorrow(id))
            }
            MoveState::Moved | MoveState::MaybeMoved => Err(OwnershipError::UseAfterMove(id)),
        }
    }

    /// Enters a bounded synchronous borrow of a field of binding `id`, lent
    /// in place, returning the binding's prior state. An exclusive loan
    /// freezes the whole binding; a shared one leaves it readable.
    ///
    /// # Errors
    /// Returns [`OwnershipError`] when `id` is moved, frozen, or has an
    /// incompatible active loan.
    pub fn enter_field_borrow(
        &mut self,
        id: u32,
        exclusive: bool,
        region: u32,
    ) -> Result<MoveState, OwnershipError> {
        let Some((_, state)) = self.bindings.get_mut(&id) else {
            return Err(OwnershipError::UnknownBinding(id));
        };
        let prev = *state;
        *state = match prev {
            MoveState::Live if exclusive => MoveState::Lending { region },
            MoveState::Live
            | MoveState::Borrowed {
                exclusive: false, ..
            } if !exclusive => MoveState::Borrowed {
                exclusive: false,
                region,
            },
            MoveState::Moved | MoveState::MaybeMoved => {
                return Err(OwnershipError::UseAfterMove(id));
            }
            _ => return Err(OwnershipError::ConflictingBorrow(id)),
        };
        Ok(prev)
    }

    /// Ends a bounded synchronous borrow, verifying that `result` does not escape `region`.
    ///
    /// # Errors
    /// Returns [`OwnershipError::LoanEscapesRegion`] if `result` mentions `region`.
    pub fn exit_borrow(
        &mut self,
        id: u32,
        region: u32,
        prev: MoveState,
        result: &Ty,
    ) -> Result<(), OwnershipError> {
        if result.mentions_loan(region) {
            return Err(OwnershipError::LoanEscapesRegion { region });
        }
        if let Some((_, state)) = self.bindings.get_mut(&id) {
            *state = prev;
        }
        Ok(())
    }

    /// Joins two control-flow branches; any linear disagreement fails obligation checks.
    ///
    /// # Errors
    /// Returns [`OwnershipError::UnconsumedLinear`] if one branch moved a linear binding and
    /// the other left it live.
    pub fn join_branches(left: &Self, right: &Self) -> Result<Self, OwnershipError> {
        let mut out = BTreeMap::new();
        for (&id, (ty, lstate)) in &left.bindings {
            let Some((_, rstate)) = right.bindings.get(&id) else {
                continue;
            };
            let joined = match (*lstate, *rstate) {
                (MoveState::Live, MoveState::Live) => MoveState::Live,
                (MoveState::Moved, MoveState::Moved) => MoveState::Moved,
                (MoveState::Live, MoveState::Moved | MoveState::MaybeMoved)
                | (MoveState::Moved | MoveState::MaybeMoved, MoveState::Live) => {
                    if !ty.perm().allows_discard() {
                        return Err(OwnershipError::UnconsumedLinear(id));
                    }
                    MoveState::MaybeMoved
                }
                (MoveState::MaybeMoved, _) | (_, MoveState::MaybeMoved) => MoveState::MaybeMoved,
                (s, _) => s,
            };
            out.insert(id, (ty.clone(), joined));
        }
        Ok(Self { bindings: out })
    }

    /// Captures bindings into a closure/task with declared `cardinality`.
    ///
    /// # Errors
    /// Rejects `!Dup` captures into a `Reusable` callable, or moves after move.
    pub fn capture_into(
        &mut self,
        captures: &[u32],
        cardinality: Cardinality,
    ) -> Result<(), OwnershipError> {
        for &id in captures {
            let ty = self.use_binding(id)?;
            if !ty.perm().allows_dup() && cardinality == Cardinality::Reusable {
                return Err(OwnershipError::OnceCapturedAsReusable { binding: id });
            }
        }
        Ok(())
    }

    /// Checks scope exit: every `!Discard` (`linear`) binding must be moved.
    ///
    /// # Errors
    /// Returns [`OwnershipError::UnconsumedLinear`] for any live linear binding.
    pub fn check_scope_exit(&self) -> Result<(), OwnershipError> {
        for (&id, (ty, state)) in &self.bindings {
            if !ty.perm().allows_discard() && *state != MoveState::Moved {
                return Err(OwnershipError::UnconsumedLinear(id));
            }
        }
        Ok(())
    }
}

/// Checks callable cardinality coercion (`Reusable -> Once` allowed, `Once -> Reusable` rejected).
///
/// # Errors
/// Returns [`OwnershipError::CannotWidenOnceToReusable`] on `Once -> Reusable`.
pub const fn coerce_cardinality(from: Cardinality, to: Cardinality) -> Result<(), OwnershipError> {
    match (from, to) {
        (Cardinality::Once, Cardinality::Reusable) => {
            Err(OwnershipError::CannotWidenOnceToReusable)
        }
        _ => Ok(()),
    }
}

/// Single authoritative runtime owner of a resource handle.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Authority {
    Caller,
    Task,
    Channel,
    DeferCleanup,
    ErrdeferArmed,
    Discharged,
}

/// Runtime resource state tracked for preservation and atomic-handoff checks.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Resource {
    pub id: u32,
    pub perm: Permission,
    pub authority: Authority,
    pub loans: Vec<(u32, bool)>,
}

impl Resource {
    #[must_use]
    pub fn well_formed(&self) -> bool {
        let exclusive_ok = !self
            .loans
            .iter()
            .any(|&(_, excl)| excl && self.loans.len() != 1);
        let loans_only_caller = self.loans.is_empty() || self.authority == Authority::Caller;
        exclusive_ok && loans_only_caller
    }
}

/// Atomic single-resource event in the operational ownership model.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Event {
    EnterLoan {
        id: u32,
        region: u32,
        exclusive: bool,
    },
    ExitLoan {
        id: u32,
    },
    TransferToTask {
        id: u32,
    },
    TransferToChannel {
        id: u32,
    },
    ChannelAccept {
        id: u32,
    },
    ChannelRejectOrCancel {
        id: u32,
    },
    TransferToDefer {
        id: u32,
    },
    ArmErrdefer {
        id: u32,
    },
    ErrdeferDisarmNormal {
        id: u32,
    },
    ErrdeferTriggerAbnormal {
        id: u32,
    },
    RunCleanup {
        id: u32,
    },
    DischargeCaller {
        id: u32,
    },
}

/// Runtime store of tracked owned resources.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ResourceStore {
    next_id: u32,
    resources: BTreeMap<u32, Resource>,
}

impl ResourceStore {
    pub fn alloc(&mut self, perm: Permission) -> u32 {
        let id = self.next_id;
        self.next_id += 1;
        self.resources.insert(
            id,
            Resource {
                id,
                perm,
                authority: Authority::Caller,
                loans: Vec::new(),
            },
        );
        id
    }

    #[must_use]
    pub fn get(&self, id: u32) -> Option<&Resource> {
        self.resources.get(&id)
    }

    #[must_use]
    pub fn well_formed(&self) -> bool {
        self.resources.values().all(Resource::well_formed)
    }

    /// Checks that every linear resource has been discharged at program/scope end.
    #[must_use]
    pub fn all_linear_discharged(&self) -> bool {
        self.resources
            .values()
            .all(|r| r.perm.allows_discard() || r.authority == Authority::Discharged)
    }

    /// Executes one atomic ownership transition.
    ///
    /// # Errors
    /// Returns [`OwnershipError`] if preconditions (authority, loans, cleanup exclusivity) fail.
    pub fn step(&mut self, event: Event) -> Result<(), OwnershipError> {
        let id = match event {
            Event::EnterLoan { id, .. }
            | Event::ExitLoan { id }
            | Event::TransferToTask { id }
            | Event::TransferToChannel { id }
            | Event::ChannelAccept { id }
            | Event::ChannelRejectOrCancel { id }
            | Event::TransferToDefer { id }
            | Event::ArmErrdefer { id }
            | Event::ErrdeferDisarmNormal { id }
            | Event::ErrdeferTriggerAbnormal { id }
            | Event::RunCleanup { id }
            | Event::DischargeCaller { id } => id,
        };
        let Some(res) = self.resources.get_mut(&id) else {
            return Err(OwnershipError::UnknownResource(id));
        };
        match event {
            Event::EnterLoan {
                region, exclusive, ..
            } => {
                if res.authority != Authority::Caller {
                    return Err(OwnershipError::InvalidAuthority {
                        id,
                        authority: res.authority,
                    });
                }
                if exclusive && !res.loans.is_empty() {
                    return Err(OwnershipError::ConflictingBorrow(id));
                }
                if !exclusive && res.loans.iter().any(|&(_, e)| e) {
                    return Err(OwnershipError::ConflictingBorrow(id));
                }
                res.loans.push((region, exclusive));
                Ok(())
            }
            Event::ExitLoan { .. } => {
                if res.loans.pop().is_none() {
                    return Err(OwnershipError::InvalidAuthority {
                        id,
                        authority: res.authority,
                    });
                }
                Ok(())
            }
            Event::TransferToTask { .. } => {
                Self::transition(res, Authority::Caller, Authority::Task)
            }
            Event::TransferToChannel { .. } => {
                Self::transition(res, Authority::Caller, Authority::Channel)
            }
            Event::ChannelAccept { .. } => {
                Self::transition(res, Authority::Channel, Authority::Discharged)
            }
            Event::ChannelRejectOrCancel { .. } => {
                Self::transition(res, Authority::Channel, Authority::Caller)
            }
            Event::TransferToDefer { .. } => {
                if res.authority == Authority::ErrdeferArmed {
                    return Err(OwnershipError::CompetingCleanup(id));
                }
                Self::transition(res, Authority::Caller, Authority::DeferCleanup)
            }
            Event::ArmErrdefer { .. } => {
                if matches!(
                    res.authority,
                    Authority::DeferCleanup | Authority::ErrdeferArmed
                ) {
                    return Err(OwnershipError::CompetingCleanup(id));
                }
                Self::transition(res, Authority::Caller, Authority::ErrdeferArmed)
            }
            Event::ErrdeferDisarmNormal { .. } => {
                Self::transition(res, Authority::ErrdeferArmed, Authority::Caller)
            }
            Event::ErrdeferTriggerAbnormal { .. } => {
                Self::transition(res, Authority::ErrdeferArmed, Authority::Discharged)
            }
            Event::RunCleanup { .. } => {
                if !res.loans.is_empty() {
                    return Err(OwnershipError::ResourceLoaned(id));
                }
                if matches!(res.authority, Authority::DeferCleanup | Authority::Task) {
                    res.authority = Authority::Discharged;
                    Ok(())
                } else {
                    Err(OwnershipError::InvalidAuthority {
                        id,
                        authority: res.authority,
                    })
                }
            }
            Event::DischargeCaller { .. } => {
                Self::transition(res, Authority::Caller, Authority::Discharged)
            }
        }
    }

    fn transition(
        res: &mut Resource,
        expected: Authority,
        next: Authority,
    ) -> Result<(), OwnershipError> {
        if !res.loans.is_empty() {
            return Err(OwnershipError::ResourceLoaned(res.id));
        }
        if res.authority != expected {
            return Err(OwnershipError::InvalidAuthority {
                id: res.id,
                authority: res.authority,
            });
        }
        res.authority = next;
        Ok(())
    }
}

pub mod backend_evidence;
pub mod capabilities;
#[cfg(test)]
mod tests;
