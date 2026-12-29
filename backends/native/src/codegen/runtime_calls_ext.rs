//! Extended runtime extern declarations (`flick_array_*`, `flick_owned_*`,
//! `flick_bytes_*`) and inline RC fast-path helpers for `RuntimeEmitter`.

use super::ir_writer::{FuncWriter, ModuleWriter};
use super::numeric::LlvmVal;
use super::runtime_calls::{RuntimeEmitter, TAG_CLOSURE};
use super::types::LlvmType;
use super::unboxed::UnboxedCatalog;

impl RuntimeEmitter {
    pub fn require_array(&mut self, mw: &mut ModuleWriter) {
        self.require_rc(mw);
        self.usage.mark_array();
        mw.declare_extern(
            "flick_array_new",
            "declare noalias ptr @flick_array_new(i32, i32, i32, i32, i16) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_array_clone",
            "declare noalias ptr @flick_array_clone(ptr nocapture readonly, i16) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_array_concat",
            "declare noalias ptr @flick_array_concat(ptr nocapture readonly, ptr nocapture readonly) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_array_tail_slice",
            "declare noalias ptr @flick_array_tail_slice(ptr, i32) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_array_push_bytes",
            "declare ptr @flick_array_push_bytes(ptr, ptr nocapture readonly) nounwind",
        );
        mw.declare_extern(
            "flick_array_len",
            "declare i32 @flick_array_len(ptr nocapture readonly) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_array_data",
            "declare ptr @flick_array_data(ptr nocapture readonly) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_array_store_ptr",
            "declare void @flick_array_store_ptr(ptr, i32, ptr) nounwind",
        );
        mw.declare_extern(
            "flick_array_load_ptr_retained",
            "declare ptr @flick_array_load_ptr_retained(ptr nocapture readonly, i32) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_owned_new",
            "declare noalias ptr @flick_owned_new(ptr, i32, i32) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_owned_len",
            "declare i32 @flick_owned_len(ptr nocapture readonly) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_owned_start",
            "declare i32 @flick_owned_start(ptr nocapture readonly) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_owned_end",
            "declare i32 @flick_owned_end(ptr nocapture readonly) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_owned_backing",
            "declare ptr @flick_owned_backing(ptr nocapture readonly) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_owned_data_ptr",
            "declare ptr @flick_owned_data_ptr(ptr nocapture readonly) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_owned_slice_view",
            "declare noalias ptr @flick_owned_slice_view(ptr nocapture readonly) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_owned_to_list",
            "declare noalias ptr @flick_owned_to_list(ptr nocapture readonly) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_owned_join_check",
            "declare i32 @flick_owned_join_check(ptr nocapture readonly, ptr nocapture readonly) nounwind willreturn",
        );
        mw.declare_extern(
            "flick_local_region_enter",
            "declare void @flick_local_region_enter() nounwind",
        );
        mw.declare_extern(
            "flick_local_region_exit",
            "declare void @flick_local_region_exit() nounwind",
        );
    }

    pub fn require_wasm_err(&mut self, mw: &mut ModuleWriter) {
        self.require_rc(mw);
        self.usage.mark_wasm_cabi();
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

    pub fn require_wit_cabi(&mut self, mw: &mut ModuleWriter) {
        self.require_rc(mw);
        self.usage.mark_wasm_cabi();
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

    #[expect(
        clippy::too_many_lines,
        reason = "emits paired single-threaded or thread-safe inline RC retain/release fast helpers"
    )]
    pub(super) fn ensure_rc_fast_helpers(mw: &mut ModuleWriter, mt_rc: bool) {
        if mw
            .source_map
            .iter()
            .any(|e| e.symbol == "__flick_rc_retain_fast")
        {
            return;
        }
        mw.source_map.push(super::ir_writer::SourceMapEntry {
            symbol: "__flick_rc_retain_fast".into(),
            file: "<runtime>".into(),
            line: 0,
            column: 0,
        });
        if mt_rc {
            mw.push_function(
                "\
define internal void @__flick_rc_retain_fast(ptr %obj) alwaysinline nounwind willreturn {
entry:
  %is_null = icmp eq ptr %obj, null
  br i1 %is_null, label %done, label %check
check:
  %flags_p = getelementptr inbounds %flick_header, ptr %obj, i32 0, i32 2
  %flags = load i16, ptr %flags_p, align 2
  %static = and i16 %flags, 1
  %skip = icmp ne i16 %static, 0
  br i1 %skip, label %done, label %slow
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
  %static = and i16 %flags, 1
  %skip = icmp ne i16 %static, 0
  br i1 %skip, label %done, label %slow
slow:
  tail call void @flick_rc_release(ptr %obj)
  ret void
done:
  ret void
}",
            );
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

    /// Emits a heap closure aggregate whose slot 0 holds the entry function pointer
    /// and remaining slots hold managed/unboxed captures released on drop.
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
