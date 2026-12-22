//! In-process `flick test --target vm` execution on `flick_vm::{reference, engine, engine::native}`.
//! [`setup`] and [`run_compiled`] are the runner the REPL's `:test` shares.

use std::fmt::Display;
use std::io::{self, Write as _};
use std::path::PathBuf;
use std::process::ExitCode;
use std::slice;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use flick_backend::Verb;
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::ir::memory::Name as MemoryName;
use flick_core::project::{self, Compilation, Project, TargetOverride};
use flick_core::source::{FileId, SourceMap, Span};
use flick_vm::engine::{self, native};
use flick_vm::ffi::link_program;
use flick_vm::image::ImagePlugin;
use flick_vm::reference::{
    DiscoveredTest, Heap, HostMode, OnlyMode, TestRunOptions, TestRunOutcome,
    discover_tests_program_with_host, execute_tests_program_with_options, format_forbid_only,
};
use flick_vm::runtime::Service;
use flick_vm::sandbox::{CapabilitySet, check_program_capabilities};

use super::extensions::{self, SuiteSandbox};
use super::test_report::{ReportItem, push_suite_results, render_report, use_color};
use super::{Execution, VmTier, lower, resolve_execution, target_override};
use crate::args::{GlobalArguments, Reporter, TestArguments};
use crate::backends::options;
use crate::commands::build;
use crate::commands::check::select;
use crate::progress::{Mode, Progress};
use crate::sources::{self, FsHost};
use crate::{builtins, package_cache, report};

/// What a test run of a project settles before compiling it: the tier and
/// runtime, the compiler's target and the test files asked for.
pub(crate) struct TestSetup {
    execution: Execution,
    capabilities: CapabilitySet,
    /// The VM plugins of the project's packages.
    plugins: Vec<ImagePlugin>,
    target: TargetOverride,
    wanted: Vec<PathBuf>,
    release: bool,
}

impl TestSetup {
    /// The target to compile the project and its tests for.
    pub(crate) const fn target(&self) -> &TargetOverride {
        &self.target
    }

    /// Runs only `suites` of the paths asked for; `false` when none is left,
    /// as no path asked for runs every suite.
    pub(crate) fn narrow(&mut self, suites: Vec<PathBuf>) -> bool {
        let wanted = &self.wanted;
        let kept: Vec<PathBuf> = (suites.into_iter())
            .filter(|suite| wanted.is_empty() || wanted.contains(suite))
            .collect();
        if kept.is_empty() {
            return false;
        }
        self.wanted = kept;
        true
    }
}

/// What a run prints, and whether a test of it failed or was interrupted.
pub(crate) struct TestReport {
    pub(crate) text: String,
    pub(crate) failed: bool,
    pub(crate) interrupted: bool,
}

/// Why a run ended before its report.
pub(crate) enum TestError {
    /// Diagnostics of the compiled sources.
    Diagnostics(Vec<Diagnostic>),
    /// An error of the runner itself.
    Runner(String),
}

/// Settles the run `options` ask of `project`; `wanted` are the test files
/// to run, all when empty.
pub(crate) fn setup(
    options: &TestArguments,
    project: &Project,
    wanted: Vec<PathBuf>,
) -> Result<TestSetup, Vec<Diagnostic>> {
    let execution = resolve_execution(
        Verb::Test,
        options.vm_tier.as_deref(),
        &options.backend_options,
        Some(project),
    )?;
    let capabilities =
        extensions::capabilities(Verb::Test, &options.backend_options, Some(project))?;
    let plugins = if execution.runtime.has(Service::VmPlugins) {
        extensions::shipped(Some(project)).map_err(|diagnostic| vec![diagnostic])?
    } else {
        Vec::new()
    };
    let target_overridden = options::resolve_target(options.target.as_deref(), Some(project))
        .is_ok_and(|(_, overridden)| overridden);
    let target = target_override(
        target_overridden,
        true,
        wanted.clone(),
        options.no_native_overrides,
    );
    Ok(TestSetup {
        execution,
        capabilities,
        plugins,
        target,
        wanted,
        release: build::release(options.profile, Some(&project.config.build)),
    })
}

pub(super) fn test(options: &TestArguments, global: &GlobalArguments) -> ExitCode {
    if options.watch {
        let diag = Diagnostic::new(
            codes::P012,
            Severity::Error,
            "`flick test --watch --target vm` is not supported yet; run without `--watch`",
        );
        report::render(global, &SourceMap::default(), &[diag]);
        return ExitCode::from(2);
    }
    let progress = Progress::new(if matches!(options.reporter, Reporter::Json) {
        Mode::Hidden
    } else {
        Mode::for_cli(global)
    });
    let mut sources = SourceMap::default();
    let host = FsHost::new();
    let fail = |sources: &SourceMap, diagnostics: Vec<Diagnostic>| -> ExitCode {
        report::render(global, sources, &diagnostics);
        report::exit_code(&diagnostics)
    };
    progress.stage("Resolving project");
    let (project, mut roots) = match select(&host, &mut sources, global.project.as_deref(), &[]) {
        Ok(selected) => selected,
        Err(diagnostic) => {
            drop(progress);
            return fail(&sources, vec![diagnostic]);
        }
    };
    let Some(project) = project else {
        return ExitCode::from(1);
    };
    let wanted: Vec<PathBuf> = options
        .paths
        .iter()
        .map(|p| project::normalize(&host.cwd.join(p)))
        .collect();
    let setup = match setup(options, &project, wanted) {
        Ok(setup) => setup,
        Err(diagnostics) => {
            drop(progress);
            return fail(&sources, diagnostics);
        }
    };
    for file in sources::test_files(&project) {
        if !roots.contains(&file) {
            roots.push(file);
        }
    }
    progress.stage("Preparing compiler");
    if let Err(diagnostic) = builtins::prepare_in(false) {
        drop(progress);
        return fail(&sources, vec![diagnostic]);
    }
    progress.stage("Compiling Flick modules");
    let (mut diagnostics, mut compilation) = package_cache::compile_for(
        &host,
        &mut sources,
        Some(&project),
        &roots,
        Some(setup.target()),
        None,
    );
    build::hooks::ir(Some(&project), &mut compilation, &mut diagnostics);
    if global.warnings_as_errors {
        diagnostics = report::promote(&diagnostics);
    }
    drop(progress);
    if !diagnostics.is_empty() {
        report::render(global, &sources, &diagnostics);
        if diagnostics.iter().any(|d| d.severity == Severity::Error) {
            return report::exit_code(&diagnostics);
        }
    }
    if global.verbose {
        eprintln!("VM runtime: {}", setup.execution.runtime.distribution);
    }
    match run_compiled(&setup, &compilation, options, use_color(global), &sources) {
        Ok(report) => {
            let mut stdout = io::stdout().lock();
            let _ = stdout.write_all(report.text.as_bytes());
            let _ = stdout.flush();
            ExitCode::from(u8::from(report.failed))
        }
        Err(TestError::Diagnostics(diagnostics)) => fail(&sources, diagnostics),
        Err(TestError::Runner(message)) => {
            eprintln!("{message}");
            ExitCode::from(1)
        }
    }
}

/// Runs the suites of `compilation` as `flick test --target vm` does: each
/// module of the test root that exports `tests`, of the files `setup` asks
/// for, lowered and run in a VM of its own. Listing evaluates the `tests`
/// values but no test body.
pub(crate) fn run_compiled(
    setup: &TestSetup,
    compilation: &Compilation,
    options: &TestArguments,
    color: bool,
    sources: &SourceMap,
) -> Result<TestReport, TestError> {
    let suites: Vec<String> = compilation
        .modules
        .iter()
        .filter(|m| m.test && m.interface.exports_value("tests"))
        .filter(|m| setup.wanted.is_empty() || setup.wanted.contains(&m.path))
        .filter(|m| compilation.module_available(&m.name))
        .map(|m| m.name.clone())
        .collect();
    let seed = options.seed.unwrap_or_else(default_seed);
    if suites.is_empty() {
        let text = if options.list {
            String::new()
        } else {
            render_report(&[], &[], seed, options.reporter, color, 0)
        };
        return Ok(TestReport {
            text,
            failed: false,
            interrupted: false,
        });
    }
    let entries: Vec<MemoryName> = suites
        .iter()
        .map(|suite| MemoryName::new(suite, "tests"))
        .collect();
    let lowered = lower::lower(compilation, &entries, setup.release).map_err(|err| {
        TestError::Diagnostics(vec![Diagnostic::new(
            codes::P012,
            Severity::Error,
            format!("VM lowering failed: {err}"),
        )])
    })?;
    super::check::check_lowered(
        setup.execution.runtime,
        &lowered,
        &entries,
        &compilation.modules,
    )
    .map_err(|diagnostic| TestError::Diagnostics(vec![diagnostic]))?;
    if let Err(err) = link_program(&lowered.program, setup.capabilities) {
        let diagnostic = super::run_attach::ffi_link_diagnostic(&err, sources);
        return Err(TestError::Diagnostics(vec![diagnostic]));
    }
    let interfaces = || extensions::declarations(&compilation.modules);
    let linked = extensions::link(
        &setup.plugins,
        interfaces,
        &lowered.program,
        setup.capabilities,
    )
    .map_err(|diagnostic| TestError::Diagnostics(vec![diagnostic]))?;
    let sandbox = linked.map(|plugins| SuiteSandbox::new(plugins, setup.capabilities));
    execute_suites(
        setup.execution.tier,
        &lowered,
        &entries,
        seed,
        options,
        sandbox.as_ref(),
        color,
        sources,
    )
}

fn default_seed() -> u32 {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    #[allow(clippy::cast_possible_truncation)]
    let seed = (nanos as u32) & 0x7fff_ffff;
    seed
}

fn prepare_error(err: &engine::PrepareError, sources: &SourceMap) -> TestError {
    let diagnostic = match err.span() {
        Some(mem_span) if (mem_span.file as usize) < sources.files().count() => Diagnostic::error(
            codes::P012,
            err.to_string(),
            Span::new(FileId::new(mem_span.file), mem_span.start, mem_span.end),
        ),
        _ => Diagnostic::new(codes::P012, Severity::Error, err.to_string()),
    };
    TestError::Diagnostics(vec![diagnostic])
}

fn runner_error(entry: &MemoryName, err: &dyn Display) -> TestError {
    TestError::Runner(format!("vm test runner error in `{}`: {err}", entry.module))
}

enum PreparedSuite {
    Reference,
    Engine(Box<engine::Prepared>),
    EngineNative(native::Prepared),
}

struct DiscoveredSuite<'a> {
    entry: &'a MemoryName,
    prepared: PreparedSuite,
    cases: Vec<DiscoveredTest>,
}

fn discover_suites<'a>(
    tier: VmTier,
    lowered: &lower::LoweredProgram,
    entries: &'a [MemoryName],
    options: TestRunOptions<'_>,
    sandbox: Option<&SuiteSandbox>,
    sources: &SourceMap,
) -> Result<Vec<DiscoveredSuite<'a>>, TestError> {
    let program = &lowered.program;
    let plugins = sandbox.map(|sandbox| &sandbox.plugins);
    let mut discovered = Vec::with_capacity(entries.len());
    for entry in entries {
        if let Some(sandbox) = sandbox {
            let capabilities = sandbox.config.capabilities;
            check_program_capabilities(program, Some(slice::from_ref(entry)), capabilities)
                .map_err(|err| runner_error(entry, &err))?;
        }
        let prepared = match tier {
            VmTier::Reference => PreparedSuite::Reference,
            VmTier::Engine => {
                let image = match (plugins, lowered.root.as_ref()) {
                    (Some(plugins), root) => {
                        engine::prepare_with_plugins(program, entry, root, plugins)
                    }
                    (None, Some(root)) => engine::prepare_rooted(program, entry, root),
                    (None, None) => engine::prepare(program, entry),
                };
                PreparedSuite::Engine(Box::new(image.map_err(|err| prepare_error(&err, sources))?))
            }
            VmTier::EngineNative => {
                let image = match (plugins, lowered.root.as_ref()) {
                    (Some(plugins), root) => {
                        native::prepare_with_plugins(program, entry, root, plugins)
                    }
                    (None, Some(root)) => native::prepare_rooted(program, entry, root),
                    (None, None) => native::prepare(program, entry),
                };
                PreparedSuite::EngineNative(image.map_err(|err| prepare_error(&err, sources))?)
            }
        };
        let mut heap = Heap::new();
        let cases_res = match &prepared {
            PreparedSuite::Reference => discover_tests_program_with_host(
                &mut heap,
                &lowered.program,
                entry,
                lowered.root.as_ref(),
                u64::MAX,
                options,
                HostMode::LiveOs,
            ),
            PreparedSuite::Engine(image) => engine::discover_prepared_tests(
                &mut heap,
                image,
                u64::MAX,
                options,
                HostMode::LiveOs,
            ),
            PreparedSuite::EngineNative(image) => native::discover_prepared_tests(
                &mut heap,
                image,
                u64::MAX,
                options,
                HostMode::LiveOs,
            ),
        };
        let cases = match cases_res {
            Ok(cases) => cases,
            Err(err) => {
                let _ = heap.finish();
                return Err(runner_error(entry, &err));
            }
        };
        if let Err(leak) = heap.finish() {
            return Err(TestError::Runner(format!(
                "vm memory leak after `{}`: {leak}",
                entry.module
            )));
        }
        discovered.push(DiscoveredSuite {
            entry,
            prepared,
            cases,
        });
    }
    Ok(discovered)
}

#[expect(clippy::too_many_arguments, reason = "test-suite execution inputs")]
fn execute_suites(
    tier: VmTier,
    lowered: &lower::LoweredProgram,
    entries: &[MemoryName],
    seed: u32,
    options: &TestArguments,
    sandbox: Option<&SuiteSandbox>,
    color: bool,
    sources: &SourceMap,
) -> Result<TestReport, TestError> {
    let run_options = TestRunOptions {
        default_timeout_ms: options.timeout,
        sandbox: sandbox.map(SuiteSandbox::as_test),
        ..TestRunOptions::default()
    };
    let discovered = discover_suites(tier, lowered, entries, run_options, sandbox, sources)?;
    if options.forbid_only {
        let marked: Vec<String> = discovered
            .iter()
            .flat_map(|suite| suite.cases.iter())
            .filter(|case| case.only)
            .map(|case| case.name.clone())
            .collect();
        if !marked.is_empty() {
            return Ok(TestReport {
                text: format_forbid_only(&marked),
                failed: true,
                interrupted: false,
            });
        }
    }
    let only_marked = discovered
        .iter()
        .flat_map(|suite| suite.cases.iter())
        .any(|case| case.only && !case.skip);
    let filter = options.filter.as_deref().unwrap_or("");
    let runs_case = |case: &DiscoveredTest| !case.skip && (!only_marked || case.only);
    if options.list {
        let mut text = String::new();
        let listed = discovered.iter().flat_map(|suite| suite.cases.iter());
        for case in listed.filter(|case| case.name.contains(filter) && runs_case(case)) {
            text.push_str(&case.name);
            text.push('\n');
        }
        return Ok(TestReport {
            text,
            failed: false,
            interrupted: false,
        });
    }

    let started = Instant::now();
    #[allow(clippy::cast_possible_wrap)]
    let seed_i32 = seed as i32;
    let run_options = TestRunOptions {
        filter: options.filter.as_deref(),
        only_mode: if only_marked {
            OnlyMode::ForceOnly
        } else {
            OnlyMode::Auto
        },
        ..run_options
    };
    let mut ran = Vec::new();
    let mut skipped = Vec::new();
    for suite in &discovered {
        let has_selected = suite
            .cases
            .iter()
            .any(|case| case.name.contains(filter) && runs_case(case));
        if !has_selected {
            for case in suite.cases.iter().filter(|case| case.name.contains(filter)) {
                skipped.push(ReportItem {
                    name: case.name.clone(),
                    status: "skipped",
                    place: None,
                    kind: None,
                    message: None,
                });
            }
            continue;
        }
        match run_discovered_suite(suite, lowered, seed_i32, run_options)? {
            TestRunOutcome::Completed(results) => {
                push_suite_results(results, &mut ran, &mut skipped);
            }
            TestRunOutcome::ForbiddenOnly(marked) => {
                return Ok(TestReport {
                    text: format_forbid_only(&marked),
                    failed: true,
                    interrupted: false,
                });
            }
        }
    }
    let elapsed_ms = started.elapsed().as_millis();
    Ok(TestReport {
        failed: ran.iter().any(|item| item.status == "failed"),
        interrupted: ran.iter().any(|item| item.kind == Some("interrupted")),
        text: render_report(&ran, &skipped, seed, options.reporter, color, elapsed_ms),
    })
}

fn run_discovered_suite(
    suite: &DiscoveredSuite<'_>,
    lowered: &lower::LoweredProgram,
    seed_i32: i32,
    run_options: TestRunOptions<'_>,
) -> Result<TestRunOutcome, TestError> {
    let mut heap = Heap::new();
    let run_res = match &suite.prepared {
        PreparedSuite::Reference => execute_tests_program_with_options(
            &mut heap,
            &lowered.program,
            suite.entry,
            lowered.root.as_ref(),
            seed_i32,
            u64::MAX,
            run_options,
            HostMode::LiveOs,
        ),
        PreparedSuite::Engine(image) => engine::execute_prepared_tests_with_options(
            &mut heap,
            image,
            seed_i32,
            u64::MAX,
            run_options,
            HostMode::LiveOs,
        ),
        PreparedSuite::EngineNative(image) => native::execute_prepared_tests_with_options(
            &mut heap,
            image,
            seed_i32,
            u64::MAX,
            run_options,
            HostMode::LiveOs,
        ),
    };
    let outcome = match run_res {
        Ok(outcome @ TestRunOutcome::Completed(_)) => outcome,
        Ok(forbidden @ TestRunOutcome::ForbiddenOnly(_)) => {
            let _ = heap.finish();
            return Ok(forbidden);
        }
        Err(err) => {
            let _ = heap.finish();
            return Err(runner_error(suite.entry, &err));
        }
    };
    if let Err(leak) = heap.finish() {
        return Err(TestError::Runner(format!(
            "vm memory leak after `{}`: {leak}",
            suite.entry.module
        )));
    }
    Ok(outcome)
}
