//! Static LLVM `declare` tables for modular C99 runtime slices.

pub(super) const UTF16_DECLS: &[(&str, &str)] = &[
    (
        "flick_utf16_from_units",
        "declare noalias ptr @flick_utf16_from_units(ptr nocapture readonly, i32) nounwind willreturn",
    ),
    (
        "flick_utf16_len",
        "declare i32 @flick_utf16_len(ptr nocapture readonly) nounwind willreturn",
    ),
    (
        "flick_utf16_concat",
        "declare noalias ptr @flick_utf16_concat(ptr nocapture readonly, ptr nocapture readonly) nounwind willreturn",
    ),
    (
        "flick_utf16_concat_owned",
        "declare ptr @flick_utf16_concat_owned(ptr, ptr nocapture readonly) nounwind willreturn",
    ),
    (
        "flick_utf16_eq",
        "declare i1 @flick_utf16_eq(ptr nocapture readonly, ptr nocapture readonly) nounwind willreturn",
    ),
    (
        "flick_utf16_cmp",
        "declare i32 @flick_utf16_cmp(ptr nocapture readonly, ptr nocapture readonly) nounwind willreturn",
    ),
    (
        "flick_utf16_from_i64",
        "declare noalias ptr @flick_utf16_from_i64(i64) nounwind willreturn",
    ),
    (
        "flick_utf16_from_u64",
        "declare noalias ptr @flick_utf16_from_u64(i64) nounwind willreturn",
    ),
    (
        "flick_utf16_slice_i32",
        "declare noalias ptr @flick_utf16_slice_i32(ptr nocapture readonly, i32, i32) nounwind willreturn",
    ),
    (
        "flick_utf16_unit_at",
        "declare zeroext i16 @flick_utf16_unit_at(ptr nocapture readonly, i32) nounwind willreturn",
    ),
    (
        "flick_utf16_index_of",
        "declare i32 @flick_utf16_index_of(ptr nocapture readonly, ptr nocapture readonly) nounwind willreturn",
    ),
    (
        "flick_utf16_last_index_of",
        "declare i32 @flick_utf16_last_index_of(ptr nocapture readonly, ptr nocapture readonly) nounwind willreturn",
    ),
];

pub(super) const CPS_DECLS: &[(&str, &str)] = &[
    (
        "flick_cps_frame_alloc",
        "declare ptr @flick_cps_frame_alloc(ptr, i32, i32, ptr)",
    ),
    (
        "flick_cps_frame_slot_ptr",
        "declare ptr @flick_cps_frame_slot_ptr(ptr, i32)",
    ),
    (
        "flick_cps_frame_set_suspend",
        "declare void @flick_cps_frame_set_suspend(ptr, i64, i32, i64)",
    ),
    (
        "flick_cps_frame_effect_id",
        "declare i64 @flick_cps_frame_effect_id(ptr)",
    ),
    (
        "flick_cps_frame_op_id",
        "declare i32 @flick_cps_frame_op_id(ptr)",
    ),
    (
        "flick_cps_frame_arg_bits",
        "declare i64 @flick_cps_frame_arg_bits(ptr)",
    ),
    (
        "flick_cps_frame_push_parent",
        "declare ptr @flick_cps_frame_push_parent(ptr, ptr)",
    ),
    (
        "flick_cps_frame_drive",
        "declare i32 @flick_cps_frame_drive(ptr, i64, ptr)",
    ),
    (
        "flick_cps_frame_drop",
        "declare void @flick_cps_frame_drop(ptr)",
    ),
];

pub(super) const ARRAY_DECLS: &[(&str, &str)] = &[
    (
        "flick_array_new",
        "declare noalias ptr @flick_array_new(i32, i32, i32, i32, i16) nounwind willreturn",
    ),
    (
        "flick_array_set_field_keys",
        "declare void @flick_array_set_field_keys(ptr, ptr) nounwind willreturn",
    ),
    (
        "flick_array_clone",
        "declare noalias ptr @flick_array_clone(ptr nocapture readonly, i16) nounwind willreturn",
    ),
    (
        "flick_array_concat",
        "declare noalias ptr @flick_array_concat(ptr nocapture readonly, ptr nocapture readonly) nounwind willreturn",
    ),
    (
        "flick_array_tail_slice",
        "declare noalias ptr @flick_array_tail_slice(ptr, i32) nounwind willreturn",
    ),
    (
        "flick_array_push_bytes",
        "declare ptr @flick_array_push_bytes(ptr, ptr nocapture readonly) nounwind",
    ),
    (
        "flick_array_len",
        "declare i32 @flick_array_len(ptr nocapture readonly) nounwind willreturn",
    ),
    (
        "flick_array_elem_kind",
        "declare i32 @flick_array_elem_kind(ptr nocapture readonly) nounwind willreturn",
    ),
    (
        "flick_array_data",
        "declare ptr @flick_array_data(ptr nocapture readonly) nounwind willreturn",
    ),
    (
        "flick_array_store_ptr",
        "declare void @flick_array_store_ptr(ptr, i32, ptr) nounwind",
    ),
    (
        "flick_array_load_ptr_retained",
        "declare ptr @flick_array_load_ptr_retained(ptr nocapture readonly, i32) nounwind willreturn",
    ),
    (
        "flick_array_load_box",
        "declare ptr @flick_array_load_box(ptr nocapture readonly, i32) nounwind willreturn",
    ),
    (
        "flick_owned_new",
        "declare noalias ptr @flick_owned_new(ptr, i32, i32) nounwind willreturn",
    ),
    (
        "flick_owned_len",
        "declare i32 @flick_owned_len(ptr nocapture readonly) nounwind willreturn",
    ),
    (
        "flick_owned_start",
        "declare i32 @flick_owned_start(ptr nocapture readonly) nounwind willreturn",
    ),
    (
        "flick_owned_end",
        "declare i32 @flick_owned_end(ptr nocapture readonly) nounwind willreturn",
    ),
    (
        "flick_owned_backing",
        "declare ptr @flick_owned_backing(ptr nocapture readonly) nounwind willreturn",
    ),
    (
        "flick_owned_data_ptr",
        "declare ptr @flick_owned_data_ptr(ptr nocapture readonly) nounwind willreturn",
    ),
    (
        "flick_owned_slice_view",
        "declare noalias ptr @flick_owned_slice_view(ptr nocapture readonly) nounwind willreturn",
    ),
    (
        "flick_owned_to_list",
        "declare noalias ptr @flick_owned_to_list(ptr nocapture readonly) nounwind willreturn",
    ),
    (
        "flick_owned_join_check",
        "declare i32 @flick_owned_join_check(ptr nocapture readonly, ptr nocapture readonly) nounwind willreturn",
    ),
    (
        "flick_local_region_enter",
        "declare void @flick_local_region_enter() nounwind",
    ),
    (
        "flick_local_region_exit",
        "declare void @flick_local_region_exit() nounwind",
    ),
];
