/// Shared initialization for production checking and direct solver regressions.
fn checker_in<'a>(
    module: &Module<'a>,
    imported: &dyn Fn(&str) -> Option<Interface>,
    builtins: &'a Builtins,
    options: Options<'a>,
    context: StaticContext<'a>,
) -> Checker<'a> {
    let mut env = Env::new(module.name, module.syntax, imported, builtins);
    if let Some(generated) = module.text.get(module.generated as usize..) {
        env.reach_from_generated(generated);
    }
    let support_errors = mem::take(&mut env.support_errors);
    let store = Store::default();
    let kinds = KindStore::for_witnesses(store.witness_authority());
    Checker {
        file: module.file,
        text: module.text,
        generated: module.generated,
        expansion: context.expansion,
        derived: derived_classes(module.tree, module.text),
        env,
        static_witnesses: context.witnesses,
        #[cfg(not(target_arch = "wasm32"))]
        module_file: context.module_file,
        store,
        kinds,
        diagnostics: support_errors
            .into_iter()
            .map(|message| Diagnostic::error(codes::P010, message, Span::new(module.file, 0, 0)))
            .collect(),
        cx: ItemCx::default(),
        signs: HashMap::new(),
        class_signs: HashMap::new(),
        opened: Vec::new(),
        contract_types: Vec::new(),
        opened_modules: Vec::new(),
        witness_counter: 0,
        indices: type_let::State::default(),
        annotation_contexts: Vec::new(),
        named_witnesses: module_contract::NamedWitnesses::default(),
        sites: vec![effects::Site::ModuleInit],
        literals: Vec::new(),
        signatures: Vec::new(),
        equalities: Vec::new(),
        recs: Vec::new(),
        row_steps: passes::RowSteps::default(),
        top: toplevel::TopLevel::default(),
        options,
        classes: classes::State::for_tracing(),
        typing: Typing::default(),
        predicates: HashMap::new(),
        proofs: proofs::Proofs::of(module.text, module.tree),
        cells: HashMap::new(),
        labels: Vec::new(),
        owners: Vec::new(),
        sync_services: Vec::new(),
        root: None,
        calls: Vec::new(),
        field_path: Vec::new(),
        func_refs: Vec::new(),
        given_param: None,
        piped_late: None,
        holes: Vec::new(),
        hole_ok: false,
        kind_vars: Vec::new(),
        let_args: 0,
        control_effects: HashSet::new(),
        builtin: builtins::builtin_sources()
            .iter()
            .any(|(name, _)| *name == module.name),
        sugar: Vec::new(),
        gadt: gadt::branch::State::default(),
        error_rows: None,
        unfolding: Vec::new(),
        capability_arg_kinds: Vec::new(),
        send_capture_vars: Vec::new(),
        skip_ir_types: context.skip_ir_types,
        logic_types: context.logic_types,
        mode: BuiltinCheckMode::Full,
    }
}

/// [`run`] over built-in modules already learned.
fn run_in(
    module: &Module,
    imported: &dyn Fn(&str) -> Option<Interface>,
    builtins: &Builtins,
    options: Options,
    interface: &mut Interface,
    context: StaticContext<'_>,
) -> (Vec<Diagnostic>, Typing, Vec<(Span, Dict)>) {
    run_in_mode(
        module,
        imported,
        builtins,
        options,
        interface,
        context,
        BuiltinCheckMode::Full,
    )
}

fn run_in_mode(
    module: &Module,
    imported: &dyn Fn(&str) -> Option<Interface>,
    builtins: &Builtins,
    options: Options,
    interface: &mut Interface,
    context: StaticContext<'_>,
    mode: BuiltinCheckMode,
) -> (Vec<Diagnostic>, Typing, Vec<(Span, Dict)>) {
    let mut checker = checker_in(module, imported, builtins, options, context);
    finish_run_in_mode(&mut checker, module, imported, interface, context, mode)
}

fn finish_run_in_mode<'a>(
    checker: &mut Checker<'a>,
    module: &Module<'a>,
    imported: &dyn Fn(&str) -> Option<Interface>,
    interface: &mut Interface,
    context: StaticContext<'a>,
    mode: BuiltinCheckMode,
) -> (Vec<Diagnostic>, Typing, Vec<(Span, Dict)>) {
    checker.mode = mode;
    checker.top.max_params_by_function = context.max_params_by_function;
    checker.top.set_exported(
        interface
            .exports
            .iter()
            .filter(|e| e.entity.module == module.name && e.entity.namespace == Namespace::Value)
            .map(|e| e.entity.name.clone()),
    );
    checker
        .classes
        .local
        .extend_from_slice(context.dictionaries);
    let static_parameters = checker.prepare_static_parameters(module);
    let static_results = checker.prepare_static_applications(module);
    checker.module(module.tree);
    checker.check_pending_indices();
    if checker.mode == BuiltinCheckMode::InterfaceOnly {
        checker.populate_own_variances();
        checker.fill(interface);
        checker.finish_static_module(
            module,
            imported,
            interface,
            static_parameters,
            &static_results,
        );
        if let Ok(support) = checker.collect_support_types(interface) {
            interface.support_types = support;
        }
        return (
            mem::take(&mut checker.diagnostics),
            Typing::default(),
            Vec::new(),
        );
    }
    checker.check_public_witnesses(module.name, interface);
    checker.report_holes();
    checker.record_call_sites();
    checker.discharge_proofs();
    checker.populate_own_variances();
    checker.fill(interface);
    checker.finish_static_module(
        module,
        imported,
        interface,
        static_parameters,
        &static_results,
    );
    checker.check_exposed_type_lets(interface);
    if checker.mode == BuiltinCheckMode::FixProbe {
        return (
            mem::take(&mut checker.diagnostics),
            Typing::default(),
            Vec::new(),
        );
    }
    checker.unannotated_codecs();
    if !checker
        .diagnostics
        .iter()
        .any(|d| d.severity == Severity::Error)
    {
        match checker.collect_support_types(interface) {
            Ok(support) => interface.support_types = support,
            Err(message) => checker.error(codes::P010, Span::new(module.file, 0, 0), message),
        }
    }
    checker.typing.declarations =
        Arc::new(checker.static_declarations(module, interface, &static_results));
    checker.static_reservations(module.tree);
    checker.stack_buffers(module.tree);
    checker.sugar_lints(module.tree);
    checker.attach_e001_mut_fixes(module, imported, context);
    let mut typing = checker.finish_typing_with(context);
    #[cfg(not(target_arch = "wasm32"))]
    if !checker.builtin {
        checker.classes.emit_stats();
    }
    let mut evidence = mem::take(&mut checker.classes.evidence);
    evidence.sort_by_key(|(span, _)| (span.start, span.end));
    if typing.automatic.is_some()
        && !checker
            .diagnostics
            .iter()
            .any(|d| d.severity == Severity::Error)
    {
        // Warnings and fixes belong to the source definition, reported
        // once even when the body has two calling conventions.
        let mut source_diagnostics = mem::take(&mut checker.diagnostics);
        checker.check_automatic_impls(&mut typing, context);
        source_diagnostics.extend(
            checker
                .diagnostics
                .drain(..)
                .filter(|d| d.severity == Severity::Error),
        );
        checker.diagnostics = source_diagnostics;
    }
    (mem::take(&mut checker.diagnostics), typing, evidence)
}
