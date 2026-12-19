//! Single audited `unsafe` boundary for C FFI (`dlopen`, `dlsym`, `libffi`, finalizers).
//! Every other VM Rust module forbids `unsafe_code`.

#![allow(unsafe_code)]

use std::cell::Cell;
use std::collections::BTreeMap;
use std::ffi::{CStr, CString, c_char, c_void};
use std::fmt;
use std::mem::size_of;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::Path;
use std::ptr::{copy_nonoverlapping, null, read, write_bytes};
use std::slice::{from_raw_parts, from_raw_parts_mut};
use std::sync::{Arc, Mutex};
use std::thread::{self, ThreadId};

use flick_core::ir::memory::{CCallAbi, CType, CodeId};
use libffi::low::ffi_cif;
use libffi::middle::{Arg, Closure, CodePtr, Ret};
use libloading::Library;

use super::callbacks::{CallbackLife, Signature, callback_closure};
use super::cif::{build_callback_cif, build_cif_for_abi};
use super::layout::type_layout;
use super::marshal::{read_c_value, write_callback_return};
use super::{
    CallbackInvoker, CallbackOutcome, CallbackTrap, FOREIGN_THREAD_CALLBACK_MESSAGE, FfiCallOutcome,
};
use flick_vm_core::{DefectSpec, Error, NativeFinalizer, Value};

/// 8-byte aligned byte storage for `libffi` arguments and return slots.
#[derive(Debug, Clone)]
pub(super) struct AlignedBuf {
    words: Vec<u64>,
    byte_len: usize,
}

impl AlignedBuf {
    pub(super) fn zeroed(byte_len: usize) -> Self {
        let word_len = byte_len.max(8).div_ceil(8);
        Self {
            words: vec![0u64; word_len],
            byte_len,
        }
    }

    pub(super) fn as_bytes(&self) -> &[u8] {
        let cap_bytes = self.words.len() * 8;
        // SAFETY: `self.words` is a contiguous initialized `[u64]` allocation of
        // `cap_bytes` bytes (`u8` has alignment 1 and every bit pattern is valid).
        let all = unsafe { from_raw_parts(self.words.as_ptr().cast::<u8>(), cap_bytes) };
        &all[..self.byte_len.min(cap_bytes)]
    }

    pub(super) fn as_bytes_mut(&mut self) -> &mut [u8] {
        let cap_bytes = self.words.len() * 8;
        // SAFETY: `self.words` is uniquely borrowed and initialized to zeroes;
        // writing arbitrary `u8` values into `u64` words preserves validity.
        let all = unsafe { from_raw_parts_mut(self.words.as_mut_ptr().cast::<u8>(), cap_bytes) };
        &mut all[..self.byte_len.min(cap_bytes)]
    }

    pub(super) fn as_arg(&self) -> Arg<'_> {
        Arg::new(&self.words[0])
    }

    pub(super) fn as_ret(&mut self) -> Ret<'_> {
        Ret::new(&mut self.words[0])
    }
}

/// Shared handle to a `dlopen`ed dynamic library.
#[derive(Debug, Clone)]
pub(super) struct LoadedLibrary(Arc<Library>);

impl LoadedLibrary {
    pub(super) fn open(resolved: &Path, raw_spec: &str) -> Result<Self, String> {
        let target = if resolved.as_os_str().is_empty() {
            Path::new(raw_spec)
        } else {
            resolved
        };
        // SAFETY: `Library::new` invokes `dlopen` on the requested shared object.
        // Callers enforce `Capability::Ffi` before reaching `LoadedLibrary::open`.
        let lib = unsafe { Library::new(target) }.map_err(|err| err.to_string())?;
        Ok(Self(Arc::new(lib)))
    }

    pub(super) fn resolve_symbol(&self, symbol: &str) -> Result<usize, String> {
        let c_sym =
            CString::new(symbol).map_err(|_| format!("symbol `{symbol}` contains a NUL byte"))?;
        // SAFETY: Lookup of an untyped C function address by NUL-terminated name;
        // `self.0` stays alive via `Arc<Library>` in `LinkedCall`.
        let sym = unsafe {
            self.0
                .get::<unsafe extern "C" fn()>(c_sym.as_bytes_with_nul())
        }
        .map_err(|err| err.to_string())?;
        Ok((*sym) as usize)
    }

    pub(super) fn resolve_finalizer(&self, symbol: &str) -> Result<RawFinalizer, String> {
        let c_sym =
            CString::new(symbol).map_err(|_| format!("symbol `{symbol}` contains a NUL byte"))?;
        // SAFETY: Resolves a `void (*)(void *)` C finalizer symbol; the library
        // handle is cloned into `RawFinalizer` so the code pointer remains mapped
        // until every `NativeHandle` referencing this finalizer has dropped.
        let sym = unsafe {
            self.0
                .get::<unsafe extern "C" fn(*mut c_void)>(c_sym.as_bytes_with_nul())
        }
        .map_err(|err| err.to_string())?;
        Ok(RawFinalizer {
            _lib: Arc::clone(&self.0),
            func: *sym,
        })
    }
}

/// Resolved `void (*)(void *)` C finalizer retaining its dynamic library.
#[derive(Clone)]
pub(super) struct RawFinalizer {
    _lib: Arc<Library>,
    // SAFETY: Resolved via `dlsym` from `_lib` and invoked only through `RawFinalizer::run`.
    func: unsafe extern "C" fn(*mut c_void),
}

impl fmt::Debug for RawFinalizer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RawFinalizer")
            .field("addr", &(self.func as usize))
            .finish_non_exhaustive()
    }
}

impl NativeFinalizer for RawFinalizer {
    fn run(&self, addr: usize) {
        // SAFETY: `NativeHandle::finalize_on_drop` guarantees an atomic one-shot
        // transition `LIVE -> FINALIZED` with `addr != 0` and disarms handles
        // transferred via `owned`, so `self.func` runs at most once on a live pointer.
        unsafe {
            (self.func)(addr as *mut c_void);
        }
    }
}

/// Copies a NUL-terminated UTF-8 C string from `addr != 0`.
pub(super) fn read_c_string_at(addr: usize) -> Result<String, DefectSpec> {
    if addr == 0 {
        return Err(DefectSpec::custom(
            "C function returned NULL for non-nullable `String`; mark the binding `nullable` for `Option String`",
        ));
    }
    // SAFETY: `addr` is a non-null `const char *` supplied across a checked C FFI
    // boundary and copied before returning control.
    let c_str = unsafe { CStr::from_ptr(addr as *const c_char) };
    c_str
        .to_str()
        .map(str::to_owned)
        .map_err(|err| DefectSpec::custom(format!("C string is not valid UTF-8: {err}")))
}

/// Type-erased borrow of the active `CallbackInvoker`, valid only during `invoke_raw_call`.
struct InvokerSlot {
    data: *mut (),
    vtable: *mut (),
}

/// The C call in progress on this thread: its invoker and the trap its callbacks report to.
struct ActiveCall {
    slot: InvokerSlot,
    trap: *const Mutex<Option<CallbackTrap>>,
}

thread_local! {
    /// The innermost `invoke_raw_call` on this thread, or null outside one.
    static ACTIVE: Cell<*const ActiveCall> = const { Cell::new(null()) };
}

/// What a cached trampoline calls, and when C may call it.
struct TrampolineState {
    owner_thread: ThreadId,
    params: Vec<CType>,
    takes_unit: bool,
    ret: CType,
    finalizers: BTreeMap<(String, String), RawFinalizer>,
    /// The function, rebuilt as a closure on the active call's heap for each call.
    code: (usize, CodeId),
    life: CallbackLife,
    returned_cstrings: Mutex<Vec<CString>>,
    late: Arc<Mutex<Option<CallbackTrap>>>,
}

impl TrampolineState {
    fn ret_slot_bytes(&self) -> usize {
        type_layout(&self.ret).size.max(size_of::<usize>())
    }
}

/// A `libffi` closure trampoline for one function and C signature, kept for
/// the life of the linked program.
pub(super) struct Trampoline {
    // Dropped BEFORE `state` because Rust drops struct fields in declaration order!
    closure: Option<Closure<'static>>,
    state: Box<TrampolineState>,
}

// SAFETY: the closure's code and `state` never change after `try_new`; `state`
// is shared through atomics and mutexes, and `trampoline_entry` checks the
// thread before it touches the VM.
unsafe impl Send for Trampoline {}
// SAFETY: as for `Send` above.
unsafe impl Sync for Trampoline {}

impl Drop for Trampoline {
    fn drop(&mut self) {
        drop(self.closure.take());
    }
}

impl Trampoline {
    pub(super) fn try_new(
        sig: &Signature<'_>,
        finalizers: BTreeMap<(String, String), RawFinalizer>,
        code: (usize, CodeId),
        life: CallbackLife,
        late: Arc<Mutex<Option<CallbackTrap>>>,
    ) -> Result<Self, Error> {
        let cif = build_callback_cif(sig.params, sig.ret).map_err(Error::NativeFfi)?;
        let state = Box::new(TrampolineState {
            owner_thread: thread::current().id(),
            params: sig.params.to_vec(),
            takes_unit: sig.takes_unit,
            ret: sig.ret.clone(),
            finalizers,
            code,
            life,
            returned_cstrings: Mutex::new(Vec::new()),
            late,
        });
        let state_ptr: *const TrampolineState = &raw const *state;
        // SAFETY: `self.closure` is dropped before `self.state` in `Drop`, so the
        // heap-allocated `TrampolineState` outlives `Closure` and never moves.
        let static_ref: &'static TrampolineState = unsafe { &*state_ptr };
        let closure = Closure::try_new(cif, trampoline_entry, static_ref).map_err(|err| {
            Error::NativeFfi(format!("failed to allocate libffi trampoline: {err:?}"))
        })?;
        Ok(Self {
            closure: Some(closure),
            state,
        })
    }

    pub(super) fn code_addr(&self) -> usize {
        self.closure
            .as_ref()
            .map_or(0, |c| (*c.code_ptr()) as usize)
    }

    pub(super) fn life(&self) -> &CallbackLife {
        &self.state.life
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "panic-contained C callback trampoline checking thread ownership, marshaling, and traps"
)]
// SAFETY: Entry point registered with `libffi::middle::Closure::try_new`; catches
// panics so unwinding never crosses C frames, and checks `owner_thread` and
// that the trampoline is armed before it reads this thread's `ACTIVE` call.
unsafe extern "C" fn trampoline_entry(
    _cif: &ffi_cif,
    result: &mut c_void,
    args: *const *const c_void,
    state: &TrampolineState,
) {
    let result_ptr = (&raw mut *result).cast::<u8>();
    let zero_len = if state.ret == CType::Void {
        0
    } else {
        state.ret_slot_bytes()
    };
    if zero_len > 0 {
        // SAFETY: `libffi` provides writable storage at `result` of at least
        // `max(sizeof(ret), sizeof(ffi_arg))` bytes for non-void callbacks.
        unsafe {
            write_bytes(result_ptr, 0, zero_len);
        }
    }

    let ran = catch_unwind(AssertUnwindSafe(|| {
        if thread::current().id() != state.owner_thread {
            record_trap(
                &state.late,
                CallbackTrap::Defect(DefectSpec::custom(FOREIGN_THREAD_CALLBACK_MESSAGE)),
            );
            return;
        }
        let active = ACTIVE.with(Cell::get);
        if active.is_null() {
            let message = state.life.outside_message();
            record_trap(
                &state.late,
                CallbackTrap::Defect(DefectSpec::custom(message)),
            );
            return;
        }
        // SAFETY: a non-null `ACTIVE` points to the `ActiveCall` on the stack of
        // the `invoke_raw_call` this thread is still running, and its `trap`
        // to that call's trap, which outlives it.
        let (slot, trap) = unsafe { (&(*active).slot, &*(*active).trap) };
        if !state.life.armed() {
            let message = state.life.disarmed_message();
            record_trap(trap, CallbackTrap::Defect(DefectSpec::custom(message)));
            return;
        }
        if trap.lock().is_ok_and(|g| g.is_some()) {
            return;
        }
        // SAFETY: on the owner thread inside `invoke_raw_call`, whose `slot`
        // borrows its invoker, and no other Rust frame holds `invoker` while C runs.
        let invoker: &mut dyn CallbackInvoker = unsafe {
            let fat: [*mut (); 2] = [slot.data, slot.vtable];
            read((&raw const fat).cast::<&mut dyn CallbackInvoker>())
        };

        let mut flick_args = Vec::with_capacity(state.params.len().max(1));
        if state.takes_unit {
            flick_args.push(Value::Unit);
        } else {
            for (idx, param_ty) in state.params.iter().enumerate() {
                let param_size = type_layout(param_ty).size.max(1);
                // SAFETY: `args` has `state.params.len()` argument pointers populated
                // by `libffi`, each pointing to `param_size` readable bytes.
                let arg_bytes = unsafe {
                    let elem_ptr = (*args.add(idx)).cast::<u8>();
                    from_raw_parts(elem_ptr, param_size)
                };
                match read_c_value(
                    invoker.heap_mut(),
                    param_ty,
                    arg_bytes,
                    false,
                    &state.finalizers,
                ) {
                    Ok(val) => flick_args.push(val),
                    Err(err) => {
                        let _ = invoker.heap_mut().drop_values(flick_args);
                        record_trap(trap, err);
                        return;
                    }
                }
            }
        }

        let closure = callback_closure(invoker.heap_mut(), state.code);
        let outcome = invoker.invoke_callback(&closure, flick_args);
        if let Err(err) = invoker.heap_mut().drop_value(closure) {
            record_trap(trap, CallbackTrap::Fault(err));
        }
        match outcome {
            CallbackOutcome::Value(ret_val) => {
                if state.ret == CType::Void {
                    if let Err(err) = invoker.heap_mut().drop_value(ret_val) {
                        record_trap(trap, CallbackTrap::Fault(err));
                    }
                    return;
                }
                let mut tmp = AlignedBuf::zeroed(zero_len);
                let mut cstrings = Vec::new();
                let write_res = write_callback_return(
                    invoker.heap_mut(),
                    &state.ret,
                    &ret_val,
                    tmp.as_bytes_mut(),
                    &mut cstrings,
                );
                let drop_res = invoker.heap_mut().drop_value(ret_val);
                if let Err(err) = write_res {
                    record_trap(trap, err);
                    return;
                }
                if let Err(err) = drop_res {
                    record_trap(trap, CallbackTrap::Fault(err));
                    return;
                }
                if !cstrings.is_empty()
                    && let Ok(mut kept) = state.returned_cstrings.lock()
                {
                    kept.extend(cstrings);
                }
                // SAFETY: `tmp` has `zero_len` initialized bytes and `result_ptr`
                // points to `zero_len` writable bytes in `libffi`'s return buffer.
                unsafe {
                    copy_nonoverlapping(tmp.as_bytes().as_ptr(), result_ptr, zero_len);
                }
            }
            CallbackOutcome::Raised(val) => record_trap(trap, CallbackTrap::Raised(val)),
            CallbackOutcome::Failed(cause) => record_trap(trap, CallbackTrap::Failed(cause)),
            CallbackOutcome::Defect(spec) => record_trap(trap, CallbackTrap::Defect(spec)),
            CallbackOutcome::Fault(err) => record_trap(trap, CallbackTrap::Fault(err)),
        }
    }));

    if ran.is_err() {
        record_trap(
            &state.late,
            CallbackTrap::Fault(Error::NativeFfi(
                "unexpected panic caught at C callback trampoline boundary".into(),
            )),
        );
    }
}

fn record_trap(slot: &Mutex<Option<CallbackTrap>>, trap: CallbackTrap) {
    if let Ok(mut guard) = slot.lock()
        && guard.is_none()
    {
        *guard = Some(trap);
    }
}

/// Executes a pre-validated C call. While it runs, the trampolines C calls on
/// this thread reach `invoker` and report to `trap`; a callback C called on
/// another thread or outside a call reports to `late`, taken after the call.
pub(super) fn invoke_raw_call(
    abi: &CCallAbi,
    func_addr: usize,
    arg_bufs: &[AlignedBuf],
    trap: &Mutex<Option<CallbackTrap>>,
    late: &Mutex<Option<CallbackTrap>>,
    finalizers: &BTreeMap<(String, String), RawFinalizer>,
    invoker: &mut dyn CallbackInvoker,
) -> Result<FfiCallOutcome, Error> {
    let cif = build_cif_for_abi(abi).map_err(Error::NativeFfi)?;
    let ffi_args: Vec<Arg<'_>> = arg_bufs.iter().map(AlignedBuf::as_arg).collect();
    let ret_len = type_layout(&abi.ret).size.max(size_of::<usize>() * 2);
    let mut ret_buf = AlignedBuf::zeroed(ret_len);

    // SAFETY: Extracts the `(data, vtable)` pair of `&mut dyn CallbackInvoker` into
    // the stack-pinned `ActiveCall`, which is this thread's `ACTIVE` only during the
    // synchronous `ffi_call` below and replaced before `call` leaves scope.
    let slot = unsafe {
        let fat: [*mut (); 2] = *(&raw const invoker).cast::<[*mut (); 2]>();
        InvokerSlot {
            data: fat[0],
            vtable: fat[1],
        }
    };
    let call = ActiveCall {
        slot,
        trap: &raw const *trap,
    };
    let outer = ACTIVE.with(|active| active.replace(&raw const call));

    let code_ptr = CodePtr(func_addr as *mut c_void);
    if abi.ret == CType::Void {
        // SAFETY: `cif` matches `abi`, `code_ptr` was resolved by `dlsym` from a
        // live `Arc<Library>`, and `ffi_args` point into live 8-byte aligned `arg_bufs`.
        unsafe {
            cif.call_return_into(code_ptr, &ffi_args, Ret::void());
        }
    } else {
        // SAFETY: Same invariants as above, plus `ret_buf` is 8-byte aligned with
        // `>= max(sizeof(ret), sizeof(ffi_arg))` writable bytes.
        unsafe {
            cif.call_return_into(code_ptr, &ffi_args, ret_buf.as_ret());
        }
    }

    ACTIVE.with(|active| active.set(outer));

    let take = |slot: &Mutex<Option<CallbackTrap>>| slot.lock().ok().and_then(|mut g| g.take());
    if let Some(caught) = take(trap).or_else(|| take(late)) {
        return Ok(match caught {
            CallbackTrap::Raised(v) => FfiCallOutcome::Raised(v),
            CallbackTrap::Failed(c) => FfiCallOutcome::Failed(c),
            CallbackTrap::Defect(d) => FfiCallOutcome::Defect(d),
            CallbackTrap::Fault(e) => return Err(e),
        });
    }

    if abi.ret == CType::Void {
        return Ok(FfiCallOutcome::Value(Value::Unit));
    }
    match read_c_value(
        invoker.heap_mut(),
        &abi.ret,
        ret_buf.as_bytes(),
        true,
        finalizers,
    ) {
        Ok(val) => Ok(FfiCallOutcome::Value(val)),
        Err(CallbackTrap::Defect(spec)) => Ok(FfiCallOutcome::Defect(spec)),
        Err(CallbackTrap::Raised(v)) => Ok(FfiCallOutcome::Raised(v)),
        Err(CallbackTrap::Failed(c)) => Ok(FfiCallOutcome::Failed(c)),
        Err(CallbackTrap::Fault(err)) => Err(err),
    }
}
