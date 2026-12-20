//! Executable reference-model check for `#1678` backend ownership facts:
//! non-duplicable moves, exclusive writable allocations, and bounded read-only
//! loans (including read-only loans over shared parents).
//!
//! Models the exact target-independent soundness boundary before backend
//! lowering:
//! 1. `NonDuplicableMove` certifies move transfer without authorizing writes.
//! 2. `ExclusiveAllocation` requires an unaliased, unescaped, uncaptured,
//!    unsliced writable allocation whose old version is dead after update.
//! 3. `ReadOnlyLoan` permits bounded reads even when the parent is shared,
//!    never authorizes writes, and respects active exclusive loans.
//! 4. Corrupt or stale claims fail closed before enabling destructive reuse.

use std::collections::BTreeSet;

use flick_ir::{
    OwnershipEvidence, OwnershipFact, OwnershipSite, StorageOp, StorageOwner, SubobjectPath,
};

use super::{MoveState, OwnershipError, Permission, Ty, UsageEnv};

/// Reason an allocation loses write exclusivity in the reference model.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Invalidation {
    Captured,
    Sliced,
    UnknownCallback,
    ForeignRetained,
    PendingCleanup,
    SharedStorage,
}

/// Independent reference-model provenance of an allocation or subobject.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AllocProvenance {
    pub permission: Permission,
    pub aliases: usize,
    pub invalidations: BTreeSet<Invalidation>,
    pub exclusive_subobjects: BTreeSet<SubobjectPath>,
}

impl AllocProvenance {
    /// Fresh unaliased writable allocation.
    #[must_use]
    pub fn fresh(permission: Permission) -> Self {
        Self {
            permission,
            aliases: 1,
            invalidations: BTreeSet::new(),
            exclusive_subobjects: BTreeSet::from([SubobjectPath::root()]),
        }
    }

    /// Returns whether `path` is provably exclusive and safe for in-place write.
    #[must_use]
    pub fn is_exclusive_writable(&self, path: &SubobjectPath) -> bool {
        if !self.invalidations.is_empty() || self.aliases > 1 {
            return false;
        }
        self.exclusive_subobjects.contains(&SubobjectPath::root())
            || self.exclusive_subobjects.contains(path)
    }

    /// Records an invalidation reason that revokes write exclusivity.
    pub fn invalidate(&mut self, reason: Invalidation) {
        self.invalidations.insert(reason);
        self.exclusive_subobjects.clear();
    }

    /// Marks the whole allocation shared (alias, slice, capture, callback, or cleanup).
    pub fn invalidate_whole(&mut self) {
        self.aliases = self.aliases.saturating_add(1);
        self.exclusive_subobjects.clear();
    }
}

/// Validates a backend ownership claim against the independent reference-model
/// provenance and lexical usage environment.
///
/// # Errors
/// Returns an actionable reason when the claim is malformed, stale, or unsound.
pub fn verify_claim(
    claim: &OwnershipEvidence,
    prov: &AllocProvenance,
    env: &UsageEnv,
    binding_id: u32,
    old_version_live_after: bool,
) -> Result<(), String> {
    claim.validate_shape().map_err(str::to_owned)?;
    match &claim.fact {
        OwnershipFact::NonDuplicableMove => {
            if prov.permission.allows_dup() {
                return Err("non-duplicable move claimed for a duplicable value".into());
            }
            match env.state(binding_id) {
                Some(MoveState::Live) => Ok(()),
                Some(MoveState::Moved | MoveState::MaybeMoved) => {
                    Err("non-duplicable move claimed on an already moved binding".into())
                }
                Some(MoveState::Borrowed { .. } | MoveState::Lending { .. }) => {
                    Err("non-duplicable move claimed while binding is actively borrowed".into())
                }
                None => Err("stale move claim references unknown binding".into()),
            }
        }
        OwnershipFact::ExclusiveAllocation { path } => {
            if old_version_live_after {
                return Err("exclusive write rejected: old version remains live".into());
            }
            if !prov.is_exclusive_writable(path) {
                return Err("exclusive write rejected: allocation is shared or escaped".into());
            }
            if matches!(
                env.state(binding_id),
                Some(MoveState::Borrowed {
                    exclusive: false,
                    ..
                })
            ) {
                return Err("exclusive write rejected: active read-only loan".into());
            }
            if matches!(env.state(binding_id), Some(MoveState::Lending { .. })) {
                return Err("exclusive write rejected: a field of the binding is lent".into());
            }
            if let OwnershipSite::Storage {
                op:
                    StorageOp::Store {
                        owner: StorageOwner::Shared,
                        ..
                    },
                ..
            } = &claim.site
            {
                return Err("shared storage cannot be exclusive".into());
            }
            Ok(())
        }
        OwnershipFact::ReadOnlyLoan {
            parent_may_be_shared,
            ..
        } => {
            // Bounded read-only loans remain sound even when the parent is shared,
            // provided no conflicting exclusive loan is active on the binding.
            if !*parent_may_be_shared && prov.aliases > 1 {
                return Err("unshared read-only loan claimed on an aliased parent".into());
            }
            if matches!(
                env.state(binding_id),
                Some(
                    MoveState::Borrowed {
                        exclusive: true,
                        ..
                    } | MoveState::Lending { .. }
                )
            ) {
                return Err("read-only loan conflicts with active exclusive borrow".into());
            }
            Ok(())
        }
    }
}

/// Checks that a shared-parent read-only loan succeeds in `UsageEnv` without
/// mutating the parent or conflicting with another read-only loan.
///
/// # Errors
/// Returns [`OwnershipError`] if borrow entry/exit violates loan scoping.
pub fn check_shared_parent_read_loan(
    env: &mut UsageEnv,
    parent_id: u32,
    region: u32,
) -> Result<(), OwnershipError> {
    let (_, prev) = env.enter_borrow(parent_id, false, region)?;
    let res = Ty::Scalar;
    env.exit_borrow(parent_id, region, prev, &res)
}

#[cfg(test)]
mod tests {
    use flick_ir::{
        OWNERSHIP_EVIDENCE_VERSION, OwnershipEvidence, OwnershipFact, OwnershipSite, SubobjectPath,
    };

    use super::{AllocProvenance, Invalidation, check_shared_parent_read_loan, verify_claim};
    use crate::ownership::{Permission, Ty, UsageEnv};

    fn update_claim(path: SubobjectPath) -> OwnershipEvidence {
        OwnershipEvidence {
            version: OWNERSHIP_EVIDENCE_VERSION,
            item: "update".into(),
            fact: OwnershipFact::ExclusiveAllocation { path },
            site: OwnershipSite::RecordUpdate {
                binding: "r".into(),
                fields: vec!["x".into()],
            },
            required_capability: None,
        }
    }

    #[test]
    fn model_distinguishes_move_exclusive_write_and_shared_read_loan() {
        let mut env = UsageEnv::default();
        env.bind(1, Ty::Owner(Permission::Linear));
        env.bind(2, Ty::Scalar);

        let linear_prov = AllocProvenance::fresh(Permission::Linear);
        let move_claim = OwnershipEvidence {
            version: OWNERSHIP_EVIDENCE_VERSION,
            item: "forward".into(),
            fact: OwnershipFact::NonDuplicableMove,
            site: OwnershipSite::MoveLocal {
                binding: "h".into(),
            },
            required_capability: None,
        };
        assert!(verify_claim(&move_claim, &linear_prov, &env, 1, false).is_ok());

        // Move claim does NOT authorize destructive writes.
        let mut bad_move = move_claim.clone();
        bad_move.site = OwnershipSite::RecordUpdate {
            binding: "h".into(),
            fields: vec!["x".into()],
        };
        assert!(verify_claim(&bad_move, &linear_prov, &env, 1, false).is_err());

        // Exclusive allocation succeeds when dead after update, fails when shared/live.
        let fresh = AllocProvenance::fresh(Permission::Unrestricted);
        let excl = update_claim(SubobjectPath::root());
        assert!(verify_claim(&excl, &fresh, &env, 2, false).is_ok());
        assert!(verify_claim(&excl, &fresh, &env, 2, true).is_err());

        // Shared parent still permits a bounded read-only loan!
        let mut shared = fresh.clone();
        shared.invalidate_whole();
        assert!(verify_claim(&excl, &shared, &env, 2, false).is_err());
        let read_loan = OwnershipEvidence {
            version: OWNERSHIP_EVIDENCE_VERSION,
            item: "read".into(),
            fact: OwnershipFact::ReadOnlyLoan {
                path: SubobjectPath::field("x"),
                parent_may_be_shared: true,
            },
            site: OwnershipSite::MoveLocal {
                binding: "r".into(),
            },
            required_capability: None,
        };
        assert!(verify_claim(&read_loan, &shared, &env, 2, false).is_ok());
        assert!(check_shared_parent_read_loan(&mut env, 2, 10).is_ok());
    }

    #[test]
    fn model_rejects_slice_capture_callback_and_cleanup_invalidations() {
        let mut env = UsageEnv::default();
        env.bind(1, Ty::Scalar);
        let excl = update_claim(SubobjectPath::root());

        for reason in [
            Invalidation::Sliced,
            Invalidation::Captured,
            Invalidation::UnknownCallback,
            Invalidation::ForeignRetained,
            Invalidation::PendingCleanup,
            Invalidation::SharedStorage,
        ] {
            let mut prov = AllocProvenance::fresh(Permission::Unrestricted);
            prov.invalidate(reason);
            assert!(verify_claim(&excl, &prov, &env, 1, false).is_err());
        }
    }
}
