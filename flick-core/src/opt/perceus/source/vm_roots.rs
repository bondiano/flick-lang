/// [`lower_roots_with_aggregates`] for native `flick/vm` execution, lowering
/// user C `foreign` bindings (`from "<library>" "<symbol>"`) with populated
/// [`flick_ir::memory::CCallAbi`] descriptors while keeping `flick:*` closed.
pub fn lower_roots_for_vm<'a>(
    modules: impl IntoIterator<Item = &'a Module>,
    declarations: impl IntoIterator<Item = &'a Interface>,
    roots: &[&Name],
    module_dirs: BTreeMap<String, String>,
    aggregates: AggregatePolicy,
    allow_native_c_ffi: bool,
) -> Result<Program, LowerError> {
    let declarations =
        scalar_context::ScalarContext::new(declarations).map_err(LowerError::Declarations)?;
    lower_in(
        modules,
        roots,
        Some(declarations),
        LowerFlags {
            allow_native_c_ffi,
            confirms_no_alloc: true,
            ..LowerFlags::default()
        },
        module_dirs,
        BTreeSet::new(),
        aggregates,
    )
}
