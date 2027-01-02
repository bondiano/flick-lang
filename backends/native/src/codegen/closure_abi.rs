//! Dual-ABI closure tagging, boxed bridge thunks, and ABI-safe indirect calls.
//!
//! Layout of `TAG_CLOSURE` heap objects:
//! - Boxed-only (`abi_tag == 0`): `{ %flick_header, i32 0, ptr @boxed_entry, caps... }`
//! - Dual-ABI (`abi_tag != 0`):   `{ %flick_header, i32 <tag>, ptr @boxed_entry, ptr @spec_entry, caps... }`
//!
//! Every closure—including C99 runtime closures (`abi_tag == 0`)—exposes a
//! uniform boxed-ABI entry `(ptr %env, ptr %arg) -> ptr` at slot 2, while
//! specialized closures also carry their zero-boxing entry at slot 3 guarded
//! by a CGU-independent structural `abi_tag`.

use std::fmt::Write as _;

use super::ir_writer::{FuncWriter, ModuleWriter};
use super::numeric::LlvmVal;
use super::runtime_calls::{RuntimeEmitter, TAG_CLOSURE};
use super::types::LlvmType;
use super::unboxed::{AggKind, UnboxedCatalog, emit_box_value, emit_unbox_value};

const FNV_OFFSET: u32 = 0x811c_9dc5;
const FNV_PRIME: u32 = 0x0100_0193;

fn fnv_byte(h: &mut u32, b: u8) {
    *h ^= u32::from(b);
    *h = h.wrapping_mul(FNV_PRIME);
}

fn fnv_u32(h: &mut u32, v: u32) {
    for b in v.to_le_bytes() {
        fnv_byte(h, b);
    }
}

fn hash_llvm_type(catalog: &UnboxedCatalog, ty: LlvmType, h: &mut u32) {
    match ty {
        LlvmType::I1 => fnv_byte(h, 1),
        LlvmType::I8 => fnv_byte(h, 2),
        LlvmType::I16 => fnv_byte(h, 3),
        LlvmType::I32 => fnv_byte(h, 4),
        LlvmType::I64 => fnv_byte(h, 5),
        LlvmType::F32 => fnv_byte(h, 6),
        LlvmType::F64 => fnv_byte(h, 7),
        LlvmType::Ptr => fnv_byte(h, 8),
        LlvmType::Agg(id) => {
            fnv_byte(h, 9);
            let layout = catalog.get(id);
            match &layout.kind {
                AggKind::Product => {
                    fnv_byte(h, 1);
                    if let Some(labels) = &layout.record_labels {
                        fnv_u32(h, u32::try_from(labels.len()).unwrap_or(0));
                        for l in labels {
                            for &b in l.as_bytes() {
                                fnv_byte(h, b);
                            }
                            fnv_byte(h, 0);
                        }
                    } else {
                        fnv_byte(h, 0);
                    }
                    fnv_u32(h, u32::try_from(layout.fields.len()).unwrap_or(0));
                    for &ft in &layout.fields {
                        hash_llvm_type(catalog, ft, h);
                    }
                }
                AggKind::OptionTag {
                    nullary_tag,
                    payload_tag,
                    payload_ty,
                } => {
                    fnv_byte(h, 2);
                    fnv_u32(h, *nullary_tag);
                    fnv_u32(h, *payload_tag);
                    hash_llvm_type(catalog, *payload_ty, h);
                }
                AggKind::TaggedUniform { ctor_arities } => {
                    fnv_byte(h, 3);
                    fnv_u32(h, u32::try_from(ctor_arities.len()).unwrap_or(0));
                    for (&tag, &arity) in ctor_arities {
                        fnv_u32(h, tag);
                        fnv_u32(h, u32::try_from(arity).unwrap_or(0));
                    }
                    for &ft in &layout.fields {
                        hash_llvm_type(catalog, ft, h);
                    }
                }
                AggKind::TaggedPacked { ctor_fields } => {
                    fnv_byte(h, 4);
                    fnv_u32(h, u32::try_from(ctor_fields.len()).unwrap_or(0));
                    for (&tag, fts) in ctor_fields {
                        fnv_u32(h, tag);
                        fnv_u32(h, u32::try_from(fts.len()).unwrap_or(0));
                        for &ft in fts {
                            hash_llvm_type(catalog, ft, h);
                        }
                    }
                    for &ft in &layout.fields {
                        hash_llvm_type(catalog, ft, h);
                    }
                }
            }
        }
    }
}

/// Returns `0` for uniform boxed ABI `(ptr) -> ptr` / `() -> ptr`, or a
/// deterministic non-zero CGU-independent structural tag for specialized ABIs.
#[must_use]
pub(super) fn closure_abi_tag(
    catalog: &UnboxedCatalog,
    param_ty: Option<LlvmType>,
    ret_ty: LlvmType,
) -> u32 {
    if ret_ty == LlvmType::Ptr && matches!(param_ty, None | Some(LlvmType::Ptr)) {
        return 0;
    }
    let mut h = FNV_OFFSET;
    match param_ty {
        None => fnv_byte(&mut h, 0),
        Some(p) => {
            fnv_byte(&mut h, 1);
            hash_llvm_type(catalog, p, &mut h);
        }
    }
    hash_llvm_type(catalog, ret_ty, &mut h);
    if h == 0 { 1 } else { h }
}

/// Emits a boxed-ABI trampoline `@<spec_fn>_box(ptr %cl.env, ptr %p.0) -> ptr`
/// forwarding into a specialized closure entry `@<spec_fn>`.
pub(super) fn emit_boxed_closure_thunk(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    spec_fn: &str,
    param_ty: Option<LlvmType>,
    ret_ty: LlvmType,
) -> String {
    let box_name = format!("{spec_fn}_box");
    let mut fw = FuncWriter::new();
    fw.start_block("entry");
    let res = if let Some(pty) = param_ty {
        let arg = if pty == LlvmType::Ptr {
            LlvmVal::new(LlvmType::Ptr, "%p.0")
        } else {
            emit_unbox_value(
                catalog,
                mw,
                rt,
                &mut fw,
                &LlvmVal::new(LlvmType::Ptr, "%p.0"),
                pty,
                true,
            )
        };
        let r = fw.fresh_reg("clb.r");
        fw.emit(&format!(
            "{r} = call {} @{spec_fn}(ptr %cl.env, {} {})",
            ret_ty.ir_name(),
            pty.ir_name(),
            arg.repr
        ));
        LlvmVal::new(ret_ty, r)
    } else {
        let r = fw.fresh_reg("clb.r");
        fw.emit(&format!(
            "{r} = call {} @{spec_fn}(ptr %cl.env)",
            ret_ty.ir_name()
        ));
        LlvmVal::new(ret_ty, r)
    };
    let out = if ret_ty == LlvmType::Ptr {
        res
    } else {
        emit_box_value(catalog, mw, rt, &mut fw, &res)
    };
    fw.emit_ret(LlvmType::Ptr, &out.repr);
    let hdr = if param_ty.is_some() {
        "ptr %cl.env, ptr %p.0"
    } else {
        "ptr %cl.env"
    };
    mw.push_function(&format!(
        "define internal ptr @{box_name}({hdr}) {{\n{fw}}}"
    ));
    box_name
}

/// Allocates a Perceus closure carrying `boxed_fn` at slot 2 and (when `abi_tag != 0`)
/// `spec_fn` at slot 3 with captures starting at slot 4.
#[expect(
    clippy::too_many_arguments,
    reason = "emits single- or dual-ABI heap closure aggregate"
)]
pub(super) fn emit_dual_abi_closure(
    mw: &mut ModuleWriter,
    fw: &mut FuncWriter,
    catalog: &UnboxedCatalog,
    rt: &mut RuntimeEmitter,
    abi_tag: u32,
    boxed_fn: &LlvmVal,
    spec_fn: &LlvmVal,
    captures: &[LlvmVal],
) -> LlvmVal {
    if abi_tag == 0 {
        return rt.emit_closure_heap_aggregate(mw, fw, catalog, spec_fn, captures);
    }
    rt.require_rc(mw);
    let mut field_types = Vec::with_capacity(2 + captures.len());
    field_types.push(LlvmType::Ptr);
    field_types.push(LlvmType::Ptr);
    for c in captures {
        field_types.push(c.ty);
    }
    let (struct_ty, total_bytes) = rt.aggregate_llvm_type(catalog, &field_types);
    if captures.is_empty() && boxed_fn.repr.starts_with('@') && spec_fn.repr.starts_with('@') {
        let mut h = 0xcbf2_9ce4_8422_2325u64;
        for b in abi_tag
            .to_le_bytes()
            .iter()
            .chain(boxed_fn.repr.as_bytes())
            .chain(b"\0")
            .chain(spec_fn.repr.as_bytes())
        {
            h ^= u64::from(*b);
            h = h.wrapping_mul(0x0100_0000_01b3);
        }
        let sym = format!("__flick_dcl_{h:016x}");
        if mw.emitted_helpers.insert(sym.clone()) {
            let tag_i32 = i32::from_ne_bytes(abi_tag.to_ne_bytes());
            let _ = writeln!(
                mw.globals,
                "@{sym} = internal constant {struct_ty} {{ %flick_header {{ i32 -1, i16 {TAG_CLOSURE}, i16 1, i32 {total_bytes}, i32 0, ptr null }}, i32 {tag_i32}, ptr {}, ptr {} }}",
                boxed_fn.repr, spec_fn.repr
            );
        }
        return LlvmVal::new(LlvmType::Ptr, format!("@{sym}"));
    }
    let drop_fn = rt.emit_drop_helper_from(mw, catalog, &struct_ty, &field_types, 2);
    let obj = fw.fresh_reg("clobj");
    fw.emit(&format!(
        "{obj} = call ptr @flick_rc_alloc(i32 {total_bytes}, i16 {TAG_CLOSURE}, ptr {drop_fn})"
    ));
    let tag_ptr = fw.fresh_reg("tagp");
    fw.emit(&format!(
        "{tag_ptr} = getelementptr inbounds {struct_ty}, ptr {obj}, i32 0, i32 1"
    ));
    let tag_i32 = i32::from_ne_bytes(abi_tag.to_ne_bytes());
    fw.emit(&format!("store i32 {tag_i32}, ptr {tag_ptr}"));
    let bp = fw.fresh_reg("bentp");
    fw.emit(&format!(
        "{bp} = getelementptr inbounds {struct_ty}, ptr {obj}, i32 0, i32 2"
    ));
    fw.emit(&format!("store ptr {}, ptr {bp}", boxed_fn.repr));
    let sp = fw.fresh_reg("sentp");
    fw.emit(&format!(
        "{sp} = getelementptr inbounds {struct_ty}, ptr {obj}, i32 0, i32 3"
    ));
    fw.emit(&format!("store ptr {}, ptr {sp}", spec_fn.repr));
    for (idx, cap) in captures.iter().enumerate() {
        let fptr = fw.fresh_reg("capp");
        fw.emit(&format!(
            "{fptr} = getelementptr inbounds {struct_ty}, ptr {obj}, i32 0, i32 {}",
            idx + 4
        ));
        fw.emit(&format!(
            "store {} {}, ptr {fptr}",
            cap.ty.ir_name(),
            cap.repr
        ));
    }
    LlvmVal::new(LlvmType::Ptr, obj)
}

/// Emits one ABI-safe indirect closure call step inside `fw`.
///
/// Boxed-ABI calls (`want_tag == 0`) load slot 2 directly with zero branching.
/// Specialized-ABI calls compare slot 1 (`abi_tag`) against `want_tag`:
/// - match: call specialized slot 3 directly with zero boxing;
/// - mismatch: box arg if needed, call boxed slot 2, and unbox return if needed.
pub(super) fn emit_closure_step_call(
    catalog: &UnboxedCatalog,
    mw: &mut ModuleWriter,
    rt: &mut RuntimeEmitter,
    fw: &mut FuncWriter,
    cl_val: &LlvmVal,
    arg: Option<&LlvmVal>,
    step_ret: LlvmType,
) -> LlvmVal {
    let want_tag = closure_abi_tag(catalog, arg.map(|a| a.ty), step_ret);
    if want_tag == 0 {
        let entry_ptr = rt.emit_load_aggregate_field(fw, catalog, cl_val, &[LlvmType::Ptr], 0);
        let res = fw.fresh_reg("clcall");
        if let Some(a) = arg {
            fw.emit(&format!(
                "{res} = call ptr {}(ptr {}, ptr {})",
                entry_ptr.repr, cl_val.repr, a.repr
            ));
        } else {
            fw.emit(&format!(
                "{res} = call ptr {}(ptr {})",
                entry_ptr.repr, cl_val.repr
            ));
        }
        return LlvmVal::new(LlvmType::Ptr, res);
    }

    let tag_val = rt.emit_load_ctor_tag(fw, cl_val);
    let matches = fw.fresh_reg("clabi.eq");
    let want_i32 = i32::from_ne_bytes(want_tag.to_ne_bytes());
    fw.emit(&format!(
        "{matches} = icmp eq i32 {}, {want_i32}",
        tag_val.repr
    ));
    let l_fast = fw.fresh_label("clabi.fast");
    let l_slow = fw.fresh_label("clabi.slow");
    let l_join = fw.fresh_label("clabi.join");
    fw.emit_term(&format!(
        "br i1 {matches}, label %{l_fast}, label %{l_slow}"
    ));

    fw.start_block(&l_fast);
    let spec_ptr =
        rt.emit_load_aggregate_field(fw, catalog, cl_val, &[LlvmType::Ptr, LlvmType::Ptr], 1);
    let fast_r = fw.fresh_reg("clcall.f");
    if let Some(a) = arg {
        fw.emit(&format!(
            "{fast_r} = call {} {}(ptr {}, {} {})",
            step_ret.ir_name(),
            spec_ptr.repr,
            cl_val.repr,
            a.ty.ir_name(),
            a.repr
        ));
    } else {
        fw.emit(&format!(
            "{fast_r} = call {} {}(ptr {})",
            step_ret.ir_name(),
            spec_ptr.repr,
            cl_val.repr
        ));
    }
    let fast_end = fw.current_block.clone();
    fw.emit_term(&format!("br label %{l_join}"));

    fw.start_block(&l_slow);
    let box_ptr = rt.emit_load_aggregate_field(fw, catalog, cl_val, &[LlvmType::Ptr], 0);
    let slow_raw = if let Some(a) = arg {
        let barg = if a.ty == LlvmType::Ptr {
            a.clone()
        } else {
            emit_box_value(catalog, mw, rt, fw, a)
        };
        let r = fw.fresh_reg("clcall.s");
        fw.emit(&format!(
            "{r} = call ptr {}(ptr {}, ptr {})",
            box_ptr.repr, cl_val.repr, barg.repr
        ));
        LlvmVal::new(LlvmType::Ptr, r)
    } else {
        let r = fw.fresh_reg("clcall.s");
        fw.emit(&format!(
            "{r} = call ptr {}(ptr {})",
            box_ptr.repr, cl_val.repr
        ));
        LlvmVal::new(LlvmType::Ptr, r)
    };
    let slow_out = if step_ret == LlvmType::Ptr {
        slow_raw
    } else {
        emit_unbox_value(catalog, mw, rt, fw, &slow_raw, step_ret, true)
    };
    let slow_end = fw.current_block.clone();
    fw.emit_term(&format!("br label %{l_join}"));

    fw.start_block(&l_join);
    let out = fw.fresh_reg("clcall");
    fw.emit(&format!(
        "{out} = phi {} [ {fast_r}, %{fast_end} ], [ {}, %{slow_end} ]",
        step_ret.ir_name(),
        slow_out.repr
    ));
    LlvmVal::new(step_ret, out)
}
