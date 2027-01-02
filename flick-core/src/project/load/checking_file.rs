// Standalone single-file checking entry point.

/// A file checked on its own takes the path of a module of a project run,
/// while resolving only built-in imports.
pub(crate) fn check_file(
    sources: &SourceMap,
    file: FileId,
    parse: Parse,
    syntax: ModuleSyntax,
    expansion: Option<Expansion>,
    derived: Vec<Diagnostic>,
    fixes: bool,
) -> Vec<Diagnostic> {
    #[cfg(feature = "ide")]
    let mode = if fixes {
        super::Mode::Fix
    } else {
        super::Mode::Check
    };
    #[cfg(not(feature = "ide"))]
    let mode = {
        let _ = fixes;
        super::Mode::Check
    };
    check_file_with(sources, file, parse, syntax, expansion, derived, mode)
}

/// [`check_file`], also proving any function contracts in `PureTotalV2`.
#[cfg(feature = "contracts")]
pub(crate) fn prove_file(
    sources: &SourceMap,
    file: FileId,
    parse: Parse,
    syntax: ModuleSyntax,
    expansion: Option<Expansion>,
    derived: Vec<Diagnostic>,
) -> Vec<Diagnostic> {
    check_file_with(sources, file, parse, syntax, expansion, derived, super::Mode::Prove)
}

#[allow(clippy::too_many_lines)]
fn check_file_with(
    sources: &SourceMap,
    file: FileId,
    parse: Parse,
    syntax: ModuleSyntax,
    expansion: Option<Expansion>,
    mut derived: Vec<Diagnostic>,
    mode: super::Mode,
) -> Vec<Diagnostic> {
    let prove_contracts = mode == super::Mode::Prove;
    let name = syntax
        .header
        .as_ref()
        .map_or(String::new(), |h| h.name.clone());
    let mut syntax = syntax;
    if syntax.packages.is_none() {
        syntax.packages = Some(types::with_uses([STD]));
    }
    let seen: Vec<&'static str> = syntax.packages.clone().unwrap_or_default();
    let sees_std = seen.contains(&STD);
    // a file on its own has the host's graph: `std` with its prelude when selected
    let prelude = types::std_prelude().filter(|_| sees_std && name != types::STD_PRELUDE);
    let syntax = match prelude {
        Some(_) => super::loader::with_std_prelude(&syntax, file),
        None => Arc::new(syntax),
    };
    let syntax = syntax.with_ids(&|path| types::official_module(path).map(str::to_owned));
    let loaded = Loaded {
        path: PathBuf::from(&sources.get(file).path),
        file,
        root: Root::Other(None),
        parse: Arc::new(parse.into()),
        syntax,
        name: name.clone(),
        expansion: expansion.map(Arc::new),
        editing: Vec::new(),
        loader: None,
        virtual_of: None,
        member_of: None,
        scope_of: None,
    };
    let modules = [loaded];
    let mut by_name = BTreeMap::new();
    by_name.insert(name, 0);
    let from_packages = BTreeMap::new();
    let precompiled = Precompiled::default();
    let watched = first_party::watched(Some(&seen));
    let watching = first_party::plugin(first_party::PACKAGE).map(|plugin| Watching {
        package: first_party::PACKAGE.to_owned(),
        plugin,
        watched: first_party::watched(Some(&seen)),
    });
    let watching: Vec<_> = watching.into_iter().collect();
    let std_projections = first_party::projections(Some(&seen));
    let projecting: Vec<_> = (!std_projections.is_empty())
        .then(|| {
            first_party::plugin(first_party::PACKAGE).map(|plugin| Projecting {
                package: first_party::PACKAGE.to_owned(),
                plugin,
                schemas: std_projections,
            })
        })
        .flatten()
        .into_iter()
        .collect();
    #[cfg_attr(not(feature = "contracts"), expect(unused_mut))]
    let mut all_contracted = HashSet::new();
    #[cfg(feature = "contracts")]
    {
        let text = modules[0]
            .expansion
            .as_ref()
            .map_or(sources.get(file).text.as_str(), |e| e.text.as_str());
        modules[0].collect_contract_names(text, &mut all_contracted);
    }
    let env_ctx = super::environment::EnvironmentContext::standalone();
    let plugin_attributes: Arc<[types::PluginAttribute]> = Arc::from([]);
    #[cfg(not(slim))]
    let package_when = BTreeMap::new();
    let visible = |name: &str| {
        (types::builtins().iter()).chain(prelude).find(|i| {
            i.module == name
                && !i.private
                && (types::implicit_package_of(name).is_none()
                    || types::sees_module(Some(&seen), name))
        })
    };
    let builtin = |name: &str| visible(name).cloned();
    // names of a module it does not see are taken on trust, and no proof is
    // about those
    let sees_all = (modules[0].syntax.imports.iter()).all(|i| visible(&i.module).is_some());
    let unloaded = (!sees_all).then_some(file).into_iter().collect();
    let known = Known::new(&modules, &[vec![0]], unloaded, HashSet::new());
    let checking = Checking {
        modules: &modules,
        sources,
        by_name: &by_name,
        from_packages: &from_packages,
        project: None,
        stages_by_class: false,
        own_package: None,
        env_ctx: &env_ctx,
        #[cfg(not(slim))]
        package_when: &package_when,
        #[cfg(not(slim))]
        own_package_when: None,
        lower: false,
        lower_failed: false,
        whole: Whole::Proving,
        #[cfg(all(feature = "ide", not(slim)))]
        observe_proofs: false,
        proving: prove_contracts,
        prove_contracts,
        selected: None,
        all_contracted: &all_contracted,
        keeps_verdicts: false,
        cached_ir: CachedIr::Dropped,
        lower_packages_only: false,
        known: &known,
        precompiled: &precompiled,
        cache: None,
        stop: None,
        watching: &watching,
        watched: &watched,
        projecting: &projecting,
        plugin_attributes: &plugin_attributes,
        privates: &BTreeMap::new(),
        repl_private_access: &BTreeMap::new(),
    };
    let output = checking.check(&modules[0], &Plain(&checking), &builtin, &builtin);
    let mut diagnostics = output.diagnostics;
    diagnostics.extend(output.refused);
    super::unknown::official_qualifiers(
        &modules[0].parse.tree,
        file,
        &modules[0].name,
        Some(&seen),
        &mut diagnostics,
    );
    diagnostics.append(&mut derived);
    super::environment::validate_standalone_when(
        &modules[0].syntax,
        sources.get(file),
        &mut diagnostics,
    );
    // a lone file has no package, so no private module of one is its own, and
    // an import of an official package outside `seen` is undeclared
    for import in &modules[0].syntax.imports {
        let package = types::implicit_package_of(&import.module)
            .or_else(|| moved_to(&import.module))
            .or_else(|| types::absent_package_of(&import.module));
        if let Some(package) = package
            && !seen.contains(&package)
        {
            diagnostics.push(super::unknown::undeclared_standalone(
                package,
                format!(
                    "module `{}` belongs to the package `{package}`, which is not declared",
                    import.module
                ),
                import.span,
            ));
            continue;
        }
        let private = |i: &Interface| i.module == import.module && i.private;
        if types::builtins().iter().any(private) {
            diagnostics.push(Diagnostic::error(
                codes::R017,
                format!(
                    "module `{}` is private to its package; import its public facade instead",
                    import.module
                ),
                import.span,
            ));
        }
    }
    #[cfg(feature = "ide")]
    if mode == super::Mode::Fix {
        Analyzed::new(&modules[0], output.typing, output.interface)
            .add_recursion_fixes(sources, &mut diagnostics);
        for module in output.inline_ide {
            module.add_recursion_fixes(sources, &mut diagnostics);
        }
    }
    Diagnostic::sort_by_span(&mut diagnostics);
    diagnostics
}
