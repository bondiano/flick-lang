//! Extended runtime extern declarations (`flick_array_*`, `flick_owned_*`,
//! `flick_bytes_*`) and inline RC fast-path helpers for `RuntimeEmitter`.

use super::ir_writer::ModuleWriter;
use super::runtime_calls::RuntimeEmitter;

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

    pub(super) fn ensure_rc_fast_helpers(mw: &mut ModuleWriter) {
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
}
