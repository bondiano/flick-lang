//! Extended runtime extern declarations (`flick_array_*`, `flick_owned_*`,
//! `flick_bytes_*`) and inline RC fast-path helpers for `RuntimeEmitter`.

use std::fmt::Write as _;

use super::ir_writer::{FuncWriter, ModuleWriter};
use super::numeric::LlvmVal;
use super::runtime_calls::{RuntimeEmitter, TAG_CLOSURE};
use super::types::LlvmType;
use super::unboxed::UnboxedCatalog;

impl RuntimeEmitter {
    pub fn require_array(&mut self, mw: &mut ModuleWriter) {
        self.require_rc(mw);
        self.usage.mark_array();
        if !mw.mark_rt_slice(1 << 6) {
            return;
        }
        for &(sym, decl) in super::runtime_decls::ARRAY_DECLS {
            mw.declare_extern(sym, decl);
        }
    }

    pub fn require_wasm_err(&mut self, mw: &mut ModuleWriter) {
        self.require_rc(mw);
        self.usage.mark_wasm_cabi();
        if !mw.mark_rt_slice(1 << 7) {
            return;
        }
        mw.declare_extern(
            "flick_wasm_err_set",
            "declare void @flick_wasm_err_set(i64, i32) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_wasm_err_pending",
            "declare i32 @flick_wasm_err_pending() nounwind willreturn",
        );
        mw.declare_extern(
            "flick_wasm_err_take",
            "declare i32 @flick_wasm_err_take(ptr, ptr) nounwind willreturn",
        );
    }

    /// Scopes of a freestanding module, which has no fibers to link them with.
    pub fn require_wasm_scope(&mut self, mw: &mut ModuleWriter) {
        self.require_wasm_err(mw);
        self.usage.mark_storage();
        for (sym, decl) in [
            (
                "flick_par_scope_current",
                "declare ptr @flick_par_scope_current() nounwind",
            ),
            (
                "flick_par_scope_swap",
                "declare ptr @flick_par_scope_swap(ptr) nounwind",
            ),
            (
                "flick_par_scope_run",
                "declare void @flick_par_scope_run(ptr, ptr, ptr)",
            ),
            (
                "flick_par_arena_make",
                "declare noalias ptr @flick_par_arena_make(ptr) nounwind",
            ),
            (
                "flick_par_arena_alloc",
                "declare noalias ptr @flick_par_arena_alloc(ptr, i64, i32)",
            ),
            (
                "flick_par_arena_get",
                "declare i64 @flick_par_arena_get(ptr)",
            ),
        ] {
            mw.declare_extern(sym, decl);
        }
    }

    pub fn require_wit_cabi(&mut self, mw: &mut ModuleWriter) {
        self.require_rc(mw);
        self.usage.mark_wasm_cabi();
        if !mw.mark_rt_slice(1 << 8) {
            return;
        }
        mw.declare_extern(
            "cabi_realloc",
            "declare ptr @cabi_realloc(ptr, i32, i32, i32) nounwind",
        );
        mw.declare_extern(
            "flick_arena_mark",
            "declare i32 @flick_arena_mark() nounwind willreturn",
        );
        mw.declare_extern(
            "flick_arena_reset",
            "declare void @flick_arena_reset(i32) nounwind",
        );
        mw.declare_extern(
            "flick_cabi_lift_utf16",
            "declare ptr @flick_cabi_lift_utf16(ptr, i32) nounwind",
        );
        mw.declare_extern(
            "flick_cabi_lower_utf16_borrowed",
            "declare i32 @flick_cabi_lower_utf16_borrowed(ptr, ptr) nounwind",
        );
        mw.declare_extern(
            "llvm.memcpy.p0.p0.i32",
            "declare void @llvm.memcpy.p0.p0.i32(ptr noalias writeonly, ptr noalias readonly, i32, i1 immarg)",
        );
        mw.declare_extern(
            "llvm.memset.p0.i32",
            "declare void @llvm.memset.p0.i32(ptr writeonly, i8, i32, i1 immarg)",
        );
    }

    pub fn require_bytes(&mut self, mw: &mut ModuleWriter) {
        self.require_utf16(mw);
        self.require_array(mw);
        self.usage.mark_bytes();
        if !mw.mark_rt_slice(1 << 9) {
            return;
        }
        mw.declare_extern(
            "flick_bytes_new",
            "declare noalias ptr @flick_bytes_new(ptr nocapture readonly, i32) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_bytes_len",
            "declare i32 @flick_bytes_len(ptr nocapture readonly) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_bytes_data",
            "declare ptr @flick_bytes_data(ptr nocapture readonly) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_bytes_at",
            "declare i32 @flick_bytes_at(ptr nocapture readonly, i32) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_bytes_get",
            "declare i1 @flick_bytes_get(ptr nocapture readonly, i32, ptr) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_bytes_slice",
            "declare noalias ptr @flick_bytes_slice(ptr nocapture readonly, i32, i32) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_bytes_equal_ct",
            "declare i1 @flick_bytes_equal_ct(ptr nocapture readonly, ptr nocapture readonly) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_bytes_encode_utf8",
            "declare noalias ptr @flick_bytes_encode_utf8(ptr nocapture readonly) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_bytes_decode_utf8",
            "declare noalias ptr @flick_bytes_decode_utf8(ptr nocapture readonly) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_bytes_encode_base64url",
            "declare noalias ptr @flick_bytes_encode_base64url(ptr nocapture readonly) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_bytes_decode_base64url",
            "declare noalias ptr @flick_bytes_decode_base64url(ptr nocapture readonly) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_bytes_to_list",
            "declare noalias ptr @flick_bytes_to_list(ptr nocapture readonly) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_bytes_from_list",
            "declare noalias ptr @flick_bytes_from_list(ptr nocapture readonly, ptr, ptr) nounwind willreturn",
        );
    }

    #[expect(
        clippy::too_many_lines,
        reason = "declares all persistent and transient collection C99 externs"
    )]
    pub fn require_collections(&mut self, mw: &mut ModuleWriter) {
        self.require_utf16(mw);
        self.require_array(mw);
        self.usage.mark_collections();
        if !mw.mark_rt_slice(1 << 10) {
            return;
        }
        for (sym, decl) in [
            (
                "flick_hamt_empty_raw",
                "declare noalias ptr @flick_hamt_empty_raw(i32) nounwind willreturn",
            ),
            (
                "flick_hamt_size_raw",
                "declare i32 @flick_hamt_size_raw(ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_hamt_insert_raw",
                "declare noalias ptr @flick_hamt_insert_raw(ptr, i32, i64, i32, i64) nounwind willreturn",
            ),
            (
                "flick_hamt_remove_raw",
                "declare noalias ptr @flick_hamt_remove_raw(ptr, i32, i64) nounwind willreturn",
            ),
            (
                "flick_hamt_get_raw",
                "declare i32 @flick_hamt_get_raw(ptr nocapture readonly, i32, i64, ptr) nounwind willreturn",
            ),
            (
                "flick_hamt_has_raw",
                "declare i32 @flick_hamt_has_raw(ptr nocapture readonly, i32, i64) nounwind willreturn",
            ),
            (
                "flick_hamt_begin_transient",
                "declare noalias ptr @flick_hamt_begin_transient(ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_hamt_insert_transient_raw",
                "declare i32 @flick_hamt_insert_transient_raw(ptr, i32, i64, i32, i64) nounwind willreturn",
            ),
            (
                "flick_hamt_remove_transient_raw",
                "declare i32 @flick_hamt_remove_transient_raw(ptr, i32, i64) nounwind willreturn",
            ),
            (
                "flick_hamt_get_transient_raw",
                "declare i32 @flick_hamt_get_transient_raw(ptr nocapture readonly, i32, i64, ptr) nounwind willreturn",
            ),
            (
                "flick_hamt_freeze",
                "declare noalias ptr @flick_hamt_freeze(ptr) nounwind willreturn",
            ),
            (
                "flick_hamt_abort",
                "declare void @flick_hamt_abort(ptr) nounwind",
            ),
            (
                "flick_trie_empty",
                "declare noalias ptr @flick_trie_empty() nounwind willreturn",
            ),
            (
                "flick_trie_size_raw",
                "declare i32 @flick_trie_size_raw(ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_trie_insert_raw",
                "declare noalias ptr @flick_trie_insert_raw(ptr, ptr nocapture readonly, i32, i64) nounwind willreturn",
            ),
            (
                "flick_trie_remove",
                "declare noalias ptr @flick_trie_remove(ptr, ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_trie_get_raw",
                "declare i32 @flick_trie_get_raw(ptr nocapture readonly, ptr nocapture readonly, ptr) nounwind willreturn",
            ),
            (
                "flick_trie_has_raw",
                "declare i32 @flick_trie_has_raw(ptr nocapture readonly, ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_trie_begin_transient",
                "declare noalias ptr @flick_trie_begin_transient(ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_trie_insert_transient_raw",
                "declare i32 @flick_trie_insert_transient_raw(ptr, ptr nocapture readonly, i32, i64) nounwind willreturn",
            ),
            (
                "flick_trie_remove_transient_raw",
                "declare i32 @flick_trie_remove_transient_raw(ptr, ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_trie_get_transient_raw",
                "declare i32 @flick_trie_get_transient_raw(ptr nocapture readonly, ptr nocapture readonly, ptr) nounwind willreturn",
            ),
            (
                "flick_trie_freeze",
                "declare noalias ptr @flick_trie_freeze(ptr) nounwind willreturn",
            ),
            (
                "flick_trie_abort",
                "declare void @flick_trie_abort(ptr) nounwind",
            ),
            (
                "flick_hashring_make",
                "declare noalias ptr @flick_hashring_make(i32) nounwind willreturn",
            ),
            (
                "flick_hashring_size_raw",
                "declare i32 @flick_hashring_size_raw(ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_hashring_has_raw",
                "declare i32 @flick_hashring_has_raw(ptr nocapture readonly, ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_hashring_get_raw",
                "declare i32 @flick_hashring_get_raw(ptr nocapture readonly, ptr nocapture readonly, ptr) nounwind willreturn",
            ),
            (
                "flick_hashring_add_raw",
                "declare noalias ptr @flick_hashring_add_raw(ptr, ptr nocapture readonly, i32, i64, double) nounwind willreturn",
            ),
            (
                "flick_hashring_remove",
                "declare noalias ptr @flick_hashring_remove(ptr, ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_hashring_begin_transient",
                "declare noalias ptr @flick_hashring_begin_transient(ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_hashring_add_transient_raw",
                "declare i32 @flick_hashring_add_transient_raw(ptr, ptr nocapture readonly, i32, i64, double) nounwind willreturn",
            ),
            (
                "flick_hashring_remove_transient_raw",
                "declare i32 @flick_hashring_remove_transient_raw(ptr, ptr nocapture readonly) nounwind willreturn",
            ),
            (
                "flick_hashring_freeze",
                "declare noalias ptr @flick_hashring_freeze(ptr) nounwind willreturn",
            ),
            (
                "flick_hashring_abort",
                "declare void @flick_hashring_abort(ptr) nounwind",
            ),
        ] {
            mw.declare_extern(sym, decl);
        }
    }

    fn emit_mt_rc_fast_helpers(mw: &mut ModuleWriter) {
        mw.push_function(
            "\
define internal void @__flick_rc_retain_fast(ptr %obj) alwaysinline nounwind willreturn {
entry:
  %is_null = icmp eq ptr %obj, null
  br i1 %is_null, label %done, label %check
check:
  %flags_p = getelementptr inbounds %flick_header, ptr %obj, i32 0, i32 2
  %flags = load i16, ptr %flags_p, align 2
  %masked = and i16 %flags, 3
  %has_flag = icmp ne i16 %masked, 0
  br i1 %has_flag, label %flagged, label %inc
flagged:
  %is_static = and i16 %flags, 1
  %skip = icmp ne i16 %is_static, 0
  br i1 %skip, label %done, label %slow
inc:
  %rc_p = getelementptr inbounds %flick_header, ptr %obj, i32 0, i32 0
  %rc = load atomic i32, ptr %rc_p monotonic, align 4
  %not_max = icmp ne i32 %rc, -1
  br i1 %not_max, label %add, label %done
add:
  %prev = atomicrmw add ptr %rc_p, i32 1 monotonic, align 4
  ret void
slow:
  %r = tail call ptr @flick_rc_retain(ptr %obj)
  ret void
done:
  ret void
}",
        );
        mw.push_function(
            "\
define internal void @__flick_rc_release_fast(ptr %obj) alwaysinline nounwind {
entry:
  %is_null = icmp eq ptr %obj, null
  br i1 %is_null, label %done, label %check
check:
  %flags_p = getelementptr inbounds %flick_header, ptr %obj, i32 0, i32 2
  %flags = load i16, ptr %flags_p, align 2
  %masked = and i16 %flags, 3
  %has_flag = icmp ne i16 %masked, 0
  br i1 %has_flag, label %flagged, label %dec
flagged:
  %is_static = and i16 %flags, 1
  %skip = icmp ne i16 %is_static, 0
  br i1 %skip, label %done, label %slow
dec:
  %rc_p = getelementptr inbounds %flick_header, ptr %obj, i32 0, i32 0
  %rc = load atomic i32, ptr %rc_p monotonic, align 4
  %is_max = icmp eq i32 %rc, -1
  br i1 %is_max, label %done, label %chk_one
chk_one:
  %shared = icmp ugt i32 %rc, 1
  br i1 %shared, label %sub, label %slow
sub:
  %prev = atomicrmw sub ptr %rc_p, i32 1 release, align 4
  %last = icmp eq i32 %prev, 1
  br i1 %last, label %reclaim, label %done
reclaim:
  fence acquire
  store i32 1, ptr %rc_p, align 4
  tail call void @flick_rc_release(ptr %obj)
  ret void
slow:
  tail call void @flick_rc_release(ptr %obj)
  ret void
done:
  ret void
}",
        );
    }

    pub(super) fn ensure_rc_fast_helpers(mw: &mut ModuleWriter, mt_rc: bool) {
        if !mw
            .emitted_helpers
            .insert("__flick_rc_retain_fast".to_owned())
        {
            return;
        }
        if mt_rc {
            Self::emit_mt_rc_fast_helpers(mw);
            return;
        }
        let retain_helper = "\
define internal void @__flick_rc_retain_fast(ptr %obj) alwaysinline nounwind willreturn {
entry:
  %is_null = icmp eq ptr %obj, null
  br i1 %is_null, label %done, label %check
check:
  %flags_p = getelementptr inbounds %flick_header, ptr %obj, i32 0, i32 2
  %flags = load i16, ptr %flags_p, align 2
  %masked = and i16 %flags, 3
  %skip = icmp ne i16 %masked, 0
  br i1 %skip, label %done, label %inc
inc:
  %rc_p = getelementptr inbounds %flick_header, ptr %obj, i32 0, i32 0
  %rc = load i32, ptr %rc_p, align 4
  %not_max = icmp ne i32 %rc, -1
  %inc_rc = add i32 %rc, 1
  %next_rc = select i1 %not_max, i32 %inc_rc, i32 %rc
  store i32 %next_rc, ptr %rc_p, align 4
  br label %done
done:
  ret void
}";
        let release_helper = "\
define internal void @__flick_rc_release_fast(ptr %obj) alwaysinline nounwind {
entry:
  %is_null = icmp eq ptr %obj, null
  br i1 %is_null, label %done, label %check
check:
  %flags_p = getelementptr inbounds %flick_header, ptr %obj, i32 0, i32 2
  %flags = load i16, ptr %flags_p, align 2
  %masked = and i16 %flags, 3
  %skip = icmp ne i16 %masked, 0
  br i1 %skip, label %done, label %dec
dec:
  %rc_p = getelementptr inbounds %flick_header, ptr %obj, i32 0, i32 0
  %rc = load i32, ptr %rc_p, align 4
  %shared = icmp ugt i32 %rc, 1
  br i1 %shared, label %store_dec, label %slow
store_dec:
  %next_rc = sub i32 %rc, 1
  store i32 %next_rc, ptr %rc_p, align 4
  br label %done
slow:
  tail call void @flick_rc_release(ptr %obj)
  ret void
done:
  ret void
}";
        mw.push_function(retain_helper);
        mw.push_function(release_helper);
    }

    /// Emits a boxed-ABI (`abi_tag == 0`) Perceus heap closure aggregate.
    pub fn emit_closure_heap_aggregate(
        &mut self,
        mw: &mut ModuleWriter,
        fw: &mut FuncWriter,
        catalog: &UnboxedCatalog,
        entry_fn: &LlvmVal,
        captures: &[LlvmVal],
    ) -> LlvmVal {
        self.require_rc(mw);
        let mut field_types = Vec::with_capacity(1 + captures.len());
        field_types.push(LlvmType::Ptr);
        for c in captures {
            field_types.push(c.ty);
        }
        let (struct_ty, total_bytes) = self.aggregate_llvm_type(catalog, &field_types);
        if captures.is_empty() && entry_fn.repr.starts_with('@') {
            let mut h = 0xcbf2_9ce4_8422_2325u64;
            for b in entry_fn.repr.as_bytes() {
                h ^= u64::from(*b);
                h = h.wrapping_mul(0x0100_0000_01b3);
            }
            let sym = format!("__flick_scl_{h:016x}");
            if mw.emitted_helpers.insert(sym.clone()) {
                let _ = writeln!(
                    mw.globals,
                    "@{sym} = internal constant {struct_ty} {{ %flick_header {{ i32 -1, i16 {TAG_CLOSURE}, i16 1, i32 {total_bytes}, i32 0, ptr null }}, i32 0, ptr {} }}",
                    entry_fn.repr
                );
            }
            return LlvmVal::new(LlvmType::Ptr, format!("@{sym}"));
        }
        let drop_fn = self.emit_drop_helper_from(mw, catalog, &struct_ty, &field_types, 1);
        let obj = fw.fresh_reg("clobj");
        fw.emit(&format!(
            "{obj} = call ptr @flick_rc_alloc(i32 {total_bytes}, i16 {TAG_CLOSURE}, ptr {drop_fn})"
        ));
        let tag_ptr = fw.fresh_reg("tagp");
        fw.emit(&format!(
            "{tag_ptr} = getelementptr inbounds {struct_ty}, ptr {obj}, i32 0, i32 1"
        ));
        fw.emit(&format!("store i32 0, ptr {tag_ptr}"));
        let entry_ptr = fw.fresh_reg("entp");
        fw.emit(&format!(
            "{entry_ptr} = getelementptr inbounds {struct_ty}, ptr {obj}, i32 0, i32 2"
        ));
        fw.emit(&format!("store ptr {}, ptr {entry_ptr}", entry_fn.repr));
        for (idx, cap) in captures.iter().enumerate() {
            let fptr = fw.fresh_reg("capp");
            fw.emit(&format!(
                "{fptr} = getelementptr inbounds {struct_ty}, ptr {obj}, i32 0, i32 {}",
                idx + 3
            ));
            fw.emit(&format!(
                "store {} {}, ptr {fptr}",
                cap.ty.ir_name(),
                cap.repr
            ));
        }
        LlvmVal::new(LlvmType::Ptr, obj)
    }
}
