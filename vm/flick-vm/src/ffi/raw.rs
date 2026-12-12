//! Single audited `unsafe` boundary for native C FFI (`dlopen`, `dlsym`,
//! `libffi` call frames, closure trampolines, and one-shot C finalizers).
//!
//! Every other module in `flick-vm` carries `#[forbid(unsafe_code)]`.

#![allow(unsafe_code)]

use std::collections::BTreeMap;
use std::ffi::{CStr, CString, c_char, c_void};
use std::fmt;
use std::mem::{replace, size_of};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::Path;
use std::ptr::{copy_nonoverlapping, null_mut, read, write_bytes};
use std::slice::{from_raw_parts, from_raw_parts_mut};
use std::sync::atomic::{AtomicPtr, Ordering};
use std::sync::{Arc, Mutex};
use std::thread::{self, ThreadId};

use flick_core::ir::memory::{CCallAbi, CType};
use libffi::low::ffi_cif;
use libffi::middle::{Arg, Cif, Closure, CodePtr, Ret, Type};
use libloading::Library;

use super::layout::type_layout;
use super::marshal::{read_c_value, write_callback_return};
use super::{
    CallbackInvoker, CallbackOutcome, CallbackTrap, FOREIGN_THREAD_CALLBACK_MESSAGE, FfiCallOutcome,
};
use crate::reference::{DefectSpec, Error, Value};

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

impl RawFinalizer {
    pub(super) fn run(&self, addr: usize) {
        // SAFETY: `NativeHandle::finalize_on_drop` guarantees an atomic one-shot
        // transition `LIVE -> FINALIZED` with `addr != 0` and disarms handles
        // transferred via `owned`, so `self.func` runs at most once on a live pointer.
        unsafe {
            (self.func)(addr as *mut c_void);
        }
    }
}

/// Converts a [`CType`] into its corresponding `libffi::middle::Type`.
pub(super) fn build_libffi_type(ty: &CType) -> Result<Type, String> {
    Ok(match ty {
        CType::Void => Type::void(),
        CType::Bool | CType::UInt8 => Type::u8(),
        CType::Int8 => Type::i8(),
        CType::Int16 => Type::i16(),
        CType::UInt16 => Type::u16(),
        CType::Int32 => Type::i32(),
        CType::UInt32 => Type::u32(),
        CType::Int64 => Type::i64(),
        CType::UInt64 => Type::u64(),
        CType::Float32 => Type::f32(),
        CType::Float64 => Type::f64(),
        CType::CString
        | CType::Bytes
        | CType::Pointer { .. }
        | CType::OpaqueHandle { .. }
        | CType::Nullable(_)
        | CType::FuncRef { .. } => Type::pointer(),
        CType::Struct { fields, .. } => {
            let mut elems = Vec::with_capacity(fields.len());
            for field in fields {
                if *field == CType::Void {
                    return Err("C `struct` cannot contain a `void` field".into());
                }
                elems.push(build_libffi_type(field)?);
            }
            Type::structure(elems)
        }
    })
}

/// Validates and builds a `libffi::middle::Cif` for `abi`.
pub(super) fn build_cif_for_abi(abi: &CCallAbi) -> Result<Cif, String> {
    let mut args = Vec::with_capacity(abi.params.len());
    for param in &abi.params {
        if *param != CType::Void {
            args.push(build_libffi_type(param)?);
        }
    }
    let ret = build_libffi_type(&abi.ret)?;
    Cif::try_new(args, ret).map_err(|err| format!("libffi rejected C signature: {err:?}"))
}

/// Validates and builds a `libffi::middle::Cif` for a `FuncRef` callback.
pub(super) fn build_callback_cif(params: &[CType], ret: &CType) -> Result<Cif, String> {
    let mut args = Vec::with_capacity(params.len());
    for param in params {
        args.push(build_libffi_type(param)?);
    }
    let ret_ty = build_libffi_type(ret)?;
    Cif::try_new(args, ret_ty).map_err(|err| format!("libffi rejected callback signature: {err:?}"))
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

/// Type-erased borrow of the active `CallbackInvoker` valid only during `invoke_prepared`.
struct InvokerSlot {
    data: *mut (),
    vtable: *mut (),
}

/// Shared state referenced by a `libffi` closure trampoline during an active C call.
pub(super) struct TrampolineState {
    owner_thread: ThreadId,
    params: Vec<CType>,
    takes_unit: bool,
    ret: CType,
    finalizers: BTreeMap<(String, String), RawFinalizer>,
    pub(super) closure_val: Value,
    active_slot: AtomicPtr<InvokerSlot>,
    returned_cstrings: Mutex<Vec<CString>>,
    trap: Arc<Mutex<Option<CallbackTrap>>>,
}

impl TrampolineState {
    fn ret_slot_bytes(&self) -> usize {
        type_layout(&self.ret).size.max(size_of::<usize>())
    }
}

/// Owns a `libffi::middle::Closure` and its pinned `TrampolineState` for one C call.
pub(super) struct ActiveTrampoline {
    // Dropped BEFORE `state` because Rust drops struct fields in declaration order!
    closure: Option<Closure<'static>>,
    state: Box<TrampolineState>,
}

impl Drop for ActiveTrampoline {
    fn drop(&mut self) {
        self.state.active_slot.store(null_mut(), Ordering::Release);
        drop(self.closure.take());
    }
}

impl ActiveTrampoline {
    pub(super) fn try_new(
        params: Vec<CType>,
        takes_unit: bool,
        ret: CType,
        finalizers: BTreeMap<(String, String), RawFinalizer>,
        closure_val: Value,
        trap: Arc<Mutex<Option<CallbackTrap>>>,
    ) -> Result<Self, Error> {
        let cif = build_callback_cif(&params, &ret).map_err(Error::NativeFfi)?;
        let state = Box::new(TrampolineState {
            owner_thread: thread::current().id(),
            params,
            takes_unit,
            ret,
            finalizers,
            closure_val,
            active_slot: AtomicPtr::new(null_mut()),
            returned_cstrings: Mutex::new(Vec::new()),
            trap,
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

    pub(super) fn take_closure_val(&mut self) -> Value {
        replace(&mut self.state.closure_val, Value::Unit)
    }

    fn arm_slot(&self, slot_ptr: *mut InvokerSlot) {
        self.state.active_slot.store(slot_ptr, Ordering::Release);
    }

    fn disarm_slot(&self) {
        self.state.active_slot.store(null_mut(), Ordering::Release);
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "panic-contained C callback trampoline checking thread ownership, marshaling, and traps"
)]
// SAFETY: Entry point registered with `libffi::middle::Closure::try_new`; catches
// panics so unwinding never crosses C frames and validates `owner_thread` before
// dereferencing `active_slot`.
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
            if let Ok(mut guard) = state.trap.lock()
                && guard.is_none()
            {
                *guard = Some(CallbackTrap::Defect(DefectSpec::custom(
                    FOREIGN_THREAD_CALLBACK_MESSAGE,
                )));
            }
            return;
        }
        if state.trap.lock().is_ok_and(|g| g.is_some()) {
            return;
        }
        let slot_ptr = state.active_slot.load(Ordering::Acquire);
        if slot_ptr.is_null() {
            if let Ok(mut guard) = state.trap.lock()
                && guard.is_none()
            {
                *guard = Some(CallbackTrap::Defect(DefectSpec::custom(
                    "C callback invoked after its owning foreign call returned",
                )));
            }
            return;
        }
        // SAFETY: Verified `current().id() == state.owner_thread` and `slot_ptr` is
        // non-null, meaning execution is synchronously inside `invoke_raw_call` on
        // this thread and no other Rust frame holds `invoker` concurrently.
        let invoker: &mut dyn CallbackInvoker = unsafe {
            let slot = &*slot_ptr;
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
                    Err(trap) => {
                        let _ = invoker.heap_mut().drop_values(flick_args);
                        record_trap(&state.trap, trap);
                        return;
                    }
                }
            }
        }

        match invoker.invoke_callback(&state.closure_val, flick_args) {
            CallbackOutcome::Value(ret_val) => {
                if state.ret == CType::Void {
                    if let Err(err) = invoker.heap_mut().drop_value(ret_val) {
                        record_trap(&state.trap, CallbackTrap::Fault(err));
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
                if let Err(trap) = write_res {
                    record_trap(&state.trap, trap);
                    return;
                }
                if let Err(err) = drop_res {
                    record_trap(&state.trap, CallbackTrap::Fault(err));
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
            CallbackOutcome::Raised(val) => record_trap(&state.trap, CallbackTrap::Raised(val)),
            CallbackOutcome::Failed(cause) => record_trap(&state.trap, CallbackTrap::Failed(cause)),
            CallbackOutcome::Defect(spec) => record_trap(&state.trap, CallbackTrap::Defect(spec)),
            CallbackOutcome::Fault(err) => record_trap(&state.trap, CallbackTrap::Fault(err)),
        }
    }));

    if ran.is_err() {
        record_trap(
            &state.trap,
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

/// Executes a pre-validated C call, arming `trampolines` with `invoker` for the
/// duration of `ffi_call` and disarming them immediately on return.
pub(super) fn invoke_raw_call(
    abi: &CCallAbi,
    func_addr: usize,
    arg_bufs: &[AlignedBuf],
    trampolines: &[ActiveTrampoline],
    trap: &Mutex<Option<CallbackTrap>>,
    finalizers: &BTreeMap<(String, String), RawFinalizer>,
    invoker: &mut dyn CallbackInvoker,
) -> Result<FfiCallOutcome, Error> {
    let cif = build_cif_for_abi(abi).map_err(Error::NativeFfi)?;
    let ffi_args: Vec<Arg<'_>> = arg_bufs.iter().map(AlignedBuf::as_arg).collect();
    let ret_len = type_layout(&abi.ret).size.max(size_of::<usize>() * 2);
    let mut ret_buf = AlignedBuf::zeroed(ret_len);

    // SAFETY: Extracts the `(data, vtable)` pair of `&mut dyn CallbackInvoker` into
    // stack-pinned `InvokerSlot`, which is armed only during the synchronous `ffi_call`
    // below and cleared in `disarm_slot` before `slot` leaves scope.
    let mut slot = unsafe {
        let fat: [*mut (); 2] = *(&raw const invoker).cast::<[*mut (); 2]>();
        InvokerSlot {
            data: fat[0],
            vtable: fat[1],
        }
    };
    let slot_ptr: *mut InvokerSlot = &raw mut slot;
    for tramp in trampolines {
        tramp.arm_slot(slot_ptr);
    }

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

    for tramp in trampolines {
        tramp.disarm_slot();
    }

    if let Some(caught) = trap.lock().ok().and_then(|mut g| g.take()) {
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
