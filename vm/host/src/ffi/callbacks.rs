//! Callbacks C may call: one cached trampoline per function and C signature
//! for the life of the linked program. A call that passes a `FuncRef` lends
//! its trampoline for the call; `keep i` keeps it armed after the call until a
//! binding with `release i` releases it. C calling a trampoline that is not
//! armed gets a zeroed result, and the VM fails with a defect naming the
//! binding when the C call returns.

use std::collections::{BTreeMap, HashMap};
use std::fmt;
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::thread::{self, ThreadId};

use flick_core::ir::memory::{CType, CodeId};
use flick_vm_core::{Data, Error, Heap, Value};

use super::CallbackTrap;
use super::raw::{RawFinalizer, Trampoline};

fn locked<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Whether C may call a trampoline, and the bindings that last passed and
/// released it, for the defect when C calls it while it is not armed.
pub(super) struct CallbackLife {
    loans: AtomicU32,
    kept: AtomicBool,
    passed: Mutex<(String, usize)>,
    released_by: Mutex<Option<String>>,
}

impl CallbackLife {
    fn new(binding: &str, param: usize) -> Self {
        Self {
            loans: AtomicU32::new(0),
            kept: AtomicBool::new(false),
            passed: Mutex::new((binding.to_owned(), param)),
            released_by: Mutex::new(None),
        }
    }

    pub(super) fn armed(&self) -> bool {
        self.loans.load(Ordering::Acquire) > 0 || self.kept.load(Ordering::Acquire)
    }

    /// Records the end of the C call that passed the trampoline as `param`
    /// of `binding`, which keeps or releases it.
    fn settle(&self, binding: &str, param: usize, keep: bool, release: bool) {
        if release {
            self.kept.store(false, Ordering::Release);
            *locked(&self.released_by) = Some(binding.to_owned());
        } else if keep || !self.kept.load(Ordering::Acquire) {
            self.kept.store(keep, Ordering::Release);
            *locked(&self.passed) = (binding.to_owned(), param);
            *locked(&self.released_by) = None;
        }
    }

    fn callback(&self) -> String {
        let (binding, param) = &*locked(&self.passed);
        format!("C called the callback passed as parameter {param} of `{binding}`")
    }

    /// The defect when C calls the trampoline while it is not armed.
    pub(super) fn disarmed_message(&self) -> String {
        let callback = self.callback();
        match &*locked(&self.released_by) {
            Some(by) => {
                format!("{callback} after it was released by `{by}`; C got a zeroed result")
            }
            None => format!(
                "{callback} after that call returned; C got a zeroed result (`keep` keeps a callback C calls later)"
            ),
        }
    }

    /// The defect when C calls the trampoline on its thread outside a call into C.
    pub(super) fn outside_message(&self) -> String {
        format!(
            "{} outside a call into C; C got a zeroed result",
            self.callback()
        )
    }
}

type Key = (ThreadId, usize, CodeId, Vec<CType>, bool, CType);

/// The trampolines of one linked program, and the trap of callbacks C calls
/// on another thread or outside a call into C.
#[derive(Default)]
pub(super) struct Callbacks {
    trampolines: Mutex<HashMap<Key, Arc<Trampoline>>>,
    pub(super) late: Arc<Mutex<Option<CallbackTrap>>>,
}

impl fmt::Debug for Callbacks {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Callbacks")
            .field("trampolines", &locked(&self.trampolines).len())
            .finish_non_exhaustive()
    }
}

/// The C function signature a `FuncRef` crosses as.
pub(super) struct Signature<'a> {
    pub(super) params: &'a [CType],
    pub(super) takes_unit: bool,
    pub(super) ret: &'a CType,
}

/// Where a `FuncRef` is passed: `param` of `binding`.
#[derive(Clone, Copy)]
pub(super) struct PassedAt<'a> {
    pub(super) binding: &'a str,
    pub(super) param: usize,
}

impl Callbacks {
    /// The trampoline of the `FuncRef` `val` with C signature `sig`, made on
    /// first use; this thread's VM calls it.
    pub(super) fn trampoline(
        &self,
        heap: &Heap,
        val: &Value,
        sig: &Signature<'_>,
        at: PassedAt<'_>,
        finalizers: &BTreeMap<(String, String), RawFinalizer>,
    ) -> Result<Arc<Trampoline>, CallbackTrap> {
        let (execution, code) = func_ref_code(heap, val)?;
        let key = (
            thread::current().id(),
            execution,
            code,
            sig.params.to_vec(),
            sig.takes_unit,
            sig.ret.clone(),
        );
        let mut trampolines = locked(&self.trampolines);
        if let Some(found) = trampolines.get(&key) {
            return Ok(Arc::clone(found));
        }
        let made = Arc::new(
            Trampoline::try_new(
                sig,
                finalizers.clone(),
                (execution, code),
                CallbackLife::new(at.binding, at.param),
                Arc::clone(&self.late),
            )
            .map_err(CallbackTrap::Fault)?,
        );
        trampolines.insert(key, Arc::clone(&made));
        Ok(made)
    }
}

/// The code of a `FuncRef`: a closure without captures.
fn func_ref_code(heap: &Heap, val: &Value) -> Result<(usize, CodeId), CallbackTrap> {
    heap.admit_ordinary(val).map_err(CallbackTrap::Fault)?;
    let not_func_ref = || {
        CallbackTrap::Fault(Error::NativeFfi(
            "a C callback must be a `FuncRef`, a function without captures".into(),
        ))
    };
    let Value::Object(token) = val else {
        return Err(not_func_ref());
    };
    match &heap.object(token.id()).map_err(CallbackTrap::Fault)?.data {
        Data::Closure {
            execution,
            code,
            captures,
        } if captures.is_empty() => Ok((*execution, *code)),
        _ => Err(not_func_ref()),
    }
}

/// The function of a trampoline as a closure on `heap`, for one call from C.
pub(super) fn callback_closure(heap: &mut Heap, (execution, code): (usize, CodeId)) -> Value {
    heap.allocate(Data::Closure {
        execution,
        code,
        captures: Vec::new(),
    })
}

/// A trampoline lent to the C call that passes it as `param`; dropping it
/// ends the loan.
pub(super) struct Loan {
    param: usize,
    trampoline: Arc<Trampoline>,
}

impl Loan {
    pub(super) fn new(param: usize, trampoline: Arc<Trampoline>) -> Self {
        trampoline.life().loans.fetch_add(1, Ordering::AcqRel);
        Self { param, trampoline }
    }
}

impl Drop for Loan {
    fn drop(&mut self) {
        self.trampoline.life().loans.fetch_sub(1, Ordering::AcqRel);
    }
}

/// After the C call of `binding` returns, keeps the trampolines it passed at
/// `keeps` and releases those at `releases`.
pub(super) fn settle(loans: &[Loan], binding: &str, keeps: &[usize], releases: &[usize]) {
    for loan in loans {
        loan.trampoline.life().settle(
            binding,
            loan.param,
            keeps.contains(&loan.param),
            releases.contains(&loan.param),
        );
    }
}
