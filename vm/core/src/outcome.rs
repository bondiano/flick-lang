//! Shared execution outcomes, test-case results, and execution identity allocator.

use std::sync::atomic::{AtomicUsize, Ordering};

use crate::causes::CauseToken;
use crate::heap::{Error, Heap, Value};

/// The result token remains owned by the caller after all execution roots
/// are released. A returned closure is safely droppable, but cannot be
/// invoked by a different execution: code identities are execution-local.
#[derive(Debug)]
pub struct Executed {
    pub value: Value,
    pub stdout: String,
}

/// An executed outcome owns exactly one token on return or typed failure.
#[derive(Debug)]
pub enum ProgramOutcome {
    Returned(Value),
    Raised(Value),
    Failed(CauseToken),
    Fault(Error),
}

impl ProgramOutcome {
    /// Releases precisely this outcome's owned root, without sweeping the heap.
    pub fn release(self, heap: &mut Heap) -> Result<(), Error> {
        match self {
            Self::Returned(value) | Self::Raised(value) => heap.drop_value(value),
            Self::Failed(cause) => heap.drop_cause(cause),
            Self::Fault(_) => Ok(()),
        }
    }
}

/// Captures output on every executed outcome, including faults and fuel exhaustion.
#[derive(Debug)]
pub struct ExecutionReport {
    pub outcome: ProgramOutcome,
    pub stdout: String,
    pub stderr: String,
}

/// Result of a single executed or skipped test case.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TestCaseResult {
    pub name: String,
    pub place: Option<String>,
    pub passed: bool,
    pub skipped: bool,
    pub message: Option<String>,
}

static NEXT_EXECUTION: AtomicUsize = AtomicUsize::new(0);

/// Allocates a globally unique execution identifier across all VM tiers and sessions.
pub fn next_execution_id() -> usize {
    NEXT_EXECUTION
        .try_update(Ordering::Relaxed, Ordering::Relaxed, |id| id.checked_add(1))
        .expect("fewer than usize::MAX VM executions")
}
