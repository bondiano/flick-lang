/// How far a run goes past checking.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Check,
    /// Like `Check`, also retaining the information for optional edits.
    #[cfg(feature = "ide")]
    Fix,
    /// Like [`Mode::Check`], also verifying contracts in selected roots.
    Prove,
    /// Like [`Mode::Compile`], also verifying contracts in selected roots: a
    /// contract that fails is no error, its verdict is kept.
    Evidence,
    /// Also lowers every module to the IR when nothing has errors.
    Compile,
    #[cfg(feature = "ide")]
    /// [`Mode::Compile`], keeping what editors need of each module.
    Analyze,
}

impl Mode {
    fn proves_contracts(self) -> bool {
        self == Self::Prove || self.keeps_verdicts()
    }

    fn keeps_verdicts(self) -> bool {
        self == Self::Evidence
    }
}

struct Output {
    diagnostics: Vec<Diagnostic>,
    compilation: Compilation,
    /// The modules of source packages to save, after a clean run.
    fresh: Vec<Fresh>,
    #[cfg(feature = "contracts")]
    contracts: Vec<ir::CheckedContract>,
    /// [`Loader::all_contracted`].
    #[cfg(feature = "contracts")]
    contracted: HashSet<(String, String)>,
    #[cfg(feature = "ide")]
    analyzed: Vec<Analyzed>,
    #[cfg(all(feature = "ide", feature = "native-project"))]
    ide_packages: BTreeMap<String, (Arc<Interface>, Option<PathBuf>)>,
    #[cfg(feature = "ide")]
    foreign_backend: types::ForeignBackendSpec,
    #[cfg(feature = "ide")]
    plugin_attributes: Arc<[types::PluginAttribute]>,
}

/// Checks `roots` (absolute `.fl` paths) and their transitive imports.
pub fn check(
    host: &dyn Host,
    sources: &mut SourceMap,
    project: Option<&Project>,
    roots: &[PathBuf],
) -> Vec<Diagnostic> {
    run(host, sources, project, roots, Mode::Check, None, None).diagnostics
}

/// [`check`], taking the modules of source packages `packages` saved and
/// giving those to save; a command that checks again and again keeps what
/// it checked in `cache`.
pub fn check_with(
    host: &dyn Host,
    sources: &mut SourceMap,
    project: Option<&Project>,
    roots: &[PathBuf],
    packages: Option<&PackageCache>,
    cache: Option<&mut ModuleCache>,
) -> (Vec<Diagnostic>, Vec<Fresh>) {
    let output = run(host, sources, project, roots, Mode::Check, cache, packages);
    (output.diagnostics, output.fresh)
}

/// [`check_with`], parameterized by a target/environment override (e.g. CLI
/// `--target` or `--environment`).
pub fn check_for(
    host: &dyn Host,
    sources: &mut SourceMap,
    project: Option<&Project>,
    roots: &[PathBuf],
    packages: Option<&PackageCache>,
    target: Option<&TargetOverride>,
    cache: Option<&mut ModuleCache>,
) -> (Vec<Diagnostic>, Vec<Fresh>) {
    let output = run_in(host, sources, project, roots, Mode::Check, cache, packages, target);
    (output.diagnostics, output.fresh)
}

/// Like [`check_for`], including optional source migrations for `check --fix`.
#[cfg(feature = "ide")]
pub fn check_for_fixes(
    host: &dyn Host,
    sources: &mut SourceMap,
    project: Option<&Project>,
    roots: &[PathBuf],
    packages: Option<&PackageCache>,
    target: Option<&TargetOverride>,
    cache: Option<&mut ModuleCache>,
) -> (Vec<Diagnostic>, Vec<Fresh>) {
    let mut output = run_in(host, sources, project, roots, Mode::Fix, cache, packages, target);
    for module in &output.analyzed {
        if roots.contains(&module.path) {
            module.add_recursion_fixes(sources, &mut output.diagnostics);
        }
    }
    (output.diagnostics, output.fresh)
}

/// Checks `roots` (absolute `.fl` paths) and their transitive imports, also
/// verifying proofs and every contract declared in `roots`.
#[cfg(feature = "contracts")]
pub fn prove(
    host: &dyn Host,
    sources: &mut SourceMap,
    project: Option<&Project>,
    roots: &[PathBuf],
) -> Vec<Diagnostic> {
    run(host, sources, project, roots, Mode::Prove, None, None).diagnostics
}

/// [`prove`], reusing saved package modules and `cache` for non-proved modules
/// while always re-proving proof and contracted modules.
#[cfg(feature = "contracts")]
pub fn prove_with(
    host: &dyn Host,
    sources: &mut SourceMap,
    project: Option<&Project>,
    roots: &[PathBuf],
    packages: Option<&PackageCache>,
    cache: Option<&mut ModuleCache>,
) -> (Vec<Diagnostic>, Vec<Fresh>) {
    let output = run(host, sources, project, roots, Mode::Prove, cache, packages);
    (output.diagnostics, output.fresh)
}

/// [`prove_with`], parameterized by a target/environment override.
#[cfg(feature = "contracts")]
pub fn prove_for(
    host: &dyn Host,
    sources: &mut SourceMap,
    project: Option<&Project>,
    roots: &[PathBuf],
    packages: Option<&PackageCache>,
    target: Option<&TargetOverride>,
    cache: Option<&mut ModuleCache>,
) -> (Vec<Diagnostic>, Vec<Fresh>) {
    let output = run_in(host, sources, project, roots, Mode::Prove, cache, packages, target);
    (output.diagnostics, output.fresh)
}

/// [`check`], also lowering every module to the IR when nothing has errors.
pub fn compile(
    host: &dyn Host,
    sources: &mut SourceMap,
    project: Option<&Project>,
    roots: &[PathBuf],
) -> (Vec<Diagnostic>, Compilation) {
    let Output {
        diagnostics,
        compilation,
        ..
    } = run(host, sources, project, roots, Mode::Compile, None, None);
    (diagnostics, compilation)
}

/// [`compile`], taking the modules of source packages `packages` saved and
/// giving those to save; `rt` overrides whether stages follow class derivation
/// (`Some(true)` for RT, `Some(false)` for Effect/Go, `None` for the project
/// default); a command that builds again and again keeps what it compiled in
/// `cache`.
pub fn compile_with(
    host: &dyn Host,
    sources: &mut SourceMap,
    project: Option<&Project>,
    roots: &[PathBuf],
    packages: Option<&PackageCache>,
    rt: Option<bool>,
    cache: Option<&mut ModuleCache>,
) -> (Vec<Diagnostic>, Compilation, Vec<Fresh>) {
    let target = rt.map(|rt| TargetOverride {
        rt: Some(rt),
        ..TargetOverride::default()
    });
    compile_for(
        host,
        sources,
        project,
        roots,
        packages,
        target.as_ref(),
        cache,
    )
}

/// [`compile_with`], parameterized by a target/option override (from CLI
/// `--target`, resolved backend options, loaded descriptor tags, or test mode).
pub fn compile_for(
    host: &dyn Host,
    sources: &mut SourceMap,
    project: Option<&Project>,
    roots: &[PathBuf],
    packages: Option<&PackageCache>,
    target: Option<&TargetOverride>,
    cache: Option<&mut ModuleCache>,
) -> (Vec<Diagnostic>, Compilation, Vec<Fresh>) {
    let mode = Mode::Compile;
    let output = run_in(host, sources, project, roots, mode, cache, packages, target);
    (output.diagnostics, output.compilation, output.fresh)
}

fn run(
    host: &dyn Host,
    sources: &mut SourceMap,
    project: Option<&Project>,
    roots: &[PathBuf],
    mode: Mode,
    cache: Option<&mut ModuleCache>,
    saved: Option<&PackageCache>,
) -> Output {
    run_in(host, sources, project, roots, mode, cache, saved, None)
}
