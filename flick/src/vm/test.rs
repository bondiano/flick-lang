//! In-process `flick test --target vm` execution on `flick_vm::{reference, engine, engine::native}`.

use std::io::{self, Write as _};
use std::path::PathBuf;
use std::process::ExitCode;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use flick_backend::Verb;
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::ir::memory::Name as MemoryName;
use flick_core::project;
use flick_core::source::{FileId, SourceMap, Span};
use flick_vm::engine::{self, native};
use flick_vm::ffi::link_program;
use flick_vm::reference::{
    DiscoveredTest, Heap, HostMode, OnlyMode, TestCaseResult, TestRunOptions, TestRunOutcome,
    discover_tests_program_with_host, execute_tests_program_with_options, format_forbid_only,
};
use flick_vm::sandbox::CapabilitySet;

use super::test_report::{ReportItem, emit_report, push_suite_results};
use super::{VmTier, lower, resolve_execution, target_override};
use crate::args::{GlobalArguments, Reporter, TestArguments};
use crate::backends::options;
use crate::commands::build;
use crate::commands::check::select;
use crate::progress::{Mode, Progress};
use crate::sources::{self, FsHost};
use crate::{builtins, package_cache, report};

#[allow(clippy::too_many_lines)]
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
    let execution = match resolve_execution(
        Verb::Test,
        options.vm_tier.as_deref(),
        &options.backend_options,
        Some(&project),
    ) {
        Ok(tier) => tier,
        Err(diagnostics) => {
            drop(progress);
            return fail(&sources, diagnostics);
        }
    };
    let target_overridden = options::resolve_target(options.target.as_deref(), Some(&project))
        .is_ok_and(|(_, overridden)| overridden);
    let mut companions = Vec::new();
    let skip = sources::skip_dirs(Some(&project));
    if project.source_root().is_dir() {
        sources::companions_skipping(
            &project.source_root().to_string_lossy(),
            &skip,
            &mut companions,
        );
    }
    roots.extend(companions.into_iter().map(PathBuf::from));
    let wanted: Vec<PathBuf> = options
        .paths
        .iter()
        .map(|p| project::normalize(&host.cwd.join(p)))
        .collect();
    progress.stage("Preparing compiler");
    if let Err(diagnostic) = builtins::prepare_in(false) {
        drop(progress);
        return fail(&sources, vec![diagnostic]);
    }
    progress.stage("Compiling Flick modules");
    let override_cfg = target_override(
        target_overridden,
        true,
        wanted.clone(),
        options.no_native_overrides,
    );
    let (mut diagnostics, mut compilation) = package_cache::compile_for(
        &host,
        &mut sources,
        Some(&project),
        &roots,
        Some(&override_cfg),
        None,
    );
    build::hooks::ir(Some(&project), &mut compilation, &mut diagnostics);
    if global.warnings_as_errors {
        diagnostics = report::promote(&diagnostics);
    }
    let has_errors = diagnostics.iter().any(|d| d.severity == Severity::Error);
    if diagnostics.is_empty() {
        drop(progress);
    } else {
        drop(progress);
        report::render(global, &sources, &diagnostics);
        if has_errors {
            return report::exit_code(&diagnostics);
        }
    }
    let suites: Vec<String> = compilation
        .modules
        .iter()
        .filter(|m| m.test && m.interface.exports_value("tests"))
        .filter(|m| wanted.is_empty() || wanted.contains(&m.path))
        .filter(|m| compilation.module_available(&m.name))
        .map(|m| m.name.clone())
        .collect();
    let seed = options.seed.unwrap_or_else(default_seed);
    if suites.is_empty() {
        if options.list {
            return ExitCode::SUCCESS;
        }
        return emit_report(&[], &[], seed, options, global, 0);
    }
    let release = build::release(options.profile, Some(&project.config.build));
    let entries: Vec<MemoryName> = suites
        .iter()
        .map(|suite| MemoryName::new(suite, "tests"))
        .collect();
    let lowered = match lower::lower(&compilation, &entries, release) {
        Ok(lowered) => lowered,
        Err(err) => {
            return fail(
                &sources,
                vec![Diagnostic::new(
                    codes::P012,
                    Severity::Error,
                    format!("VM lowering failed: {err}"),
                )],
            );
        }
    };
    if global.verbose {
        eprintln!("VM runtime: {}", execution.runtime.distribution);
    }
    if let Err(diagnostic) =
        super::check::check_lowered(execution.runtime, &lowered, &entries, &compilation.modules)
    {
        return fail(&sources, vec![diagnostic]);
    }
    execute_suites(
        execution.tier,
        &lowered,
        &entries,
        seed,
        options,
        &sources,
        global,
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

fn render_prepare_error(
    err: &engine::PrepareError,
    sources: &SourceMap,
    global: &GlobalArguments,
) -> ExitCode {
    let diagnostic = match err.span() {
        Some(mem_span) if (mem_span.file as usize) < sources.files().count() => Diagnostic::error(
            codes::P012,
            err.to_string(),
            Span::new(FileId::new(mem_span.file), mem_span.start, mem_span.end),
        ),
        _ => Diagnostic::new(codes::P012, Severity::Error, err.to_string()),
    };
    report::render(global, sources, &[diagnostic]);
    ExitCode::from(1)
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
    options: &TestArguments,
    sources: &SourceMap,
    global: &GlobalArguments,
) -> Result<Vec<DiscoveredSuite<'a>>, ExitCode> {
    let mut discovered = Vec::with_capacity(entries.len());
    for entry in entries {
        let prepared = match tier {
            VmTier::Reference => PreparedSuite::Reference,
            VmTier::Engine => {
                let image = match lowered.root.as_ref() {
                    Some(root) => engine::prepare_rooted(&lowered.program, entry, root),
                    None => engine::prepare(&lowered.program, entry),
                };
                match image {
                    Ok(image) => PreparedSuite::Engine(Box::new(image)),
                    Err(err) => return Err(render_prepare_error(&err, sources, global)),
                }
            }
            VmTier::EngineNative => {
                let image = match lowered.root.as_ref() {
                    Some(root) => native::prepare_rooted(&lowered.program, entry, root),
                    None => native::prepare(&lowered.program, entry),
                };
                match image {
                    Ok(image) => PreparedSuite::EngineNative(image),
                    Err(err) => return Err(render_prepare_error(&err, sources, global)),
                }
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
                &[],
                options.timeout,
                HostMode::LiveOs,
            ),
            PreparedSuite::Engine(image) => engine::discover_prepared_tests(
                &mut heap,
                image,
                u64::MAX,
                &[],
                options.timeout,
                HostMode::LiveOs,
            ),
            PreparedSuite::EngineNative(image) => native::discover_prepared_tests(
                &mut heap,
                image,
                u64::MAX,
                &[],
                options.timeout,
                HostMode::LiveOs,
            ),
        };
        let cases = match cases_res {
            Ok(cases) => cases,
            Err(err) => {
                let _ = heap.finish();
                eprintln!("vm test runner error in `{}`: {err}", entry.module);
                return Err(ExitCode::from(1));
            }
        };
        if let Err(leak) = heap.finish() {
            eprintln!("vm memory leak after `{}`: {leak}", entry.module);
            return Err(ExitCode::from(1));
        }
        discovered.push(DiscoveredSuite {
            entry,
            prepared,
            cases,
        });
    }
    Ok(discovered)
}

fn execute_suites(
    tier: VmTier,
    lowered: &lower::LoweredProgram,
    entries: &[MemoryName],
    seed: u32,
    options: &TestArguments,
    sources: &SourceMap,
    global: &GlobalArguments,
) -> ExitCode {
    if let Err(err) = link_program(&lowered.program, CapabilitySet::all()) {
        return super::run_attach::render_ffi_link_error(&err, sources, global);
    }
    let discovered = match discover_suites(tier, lowered, entries, options, sources, global) {
        Ok(discovered) => discovered,
        Err(code) => return code,
    };
    if options.forbid_only {
        let marked: Vec<String> = discovered
            .iter()
            .flat_map(|suite| suite.cases.iter())
            .filter(|case| case.only)
            .map(|case| case.name.clone())
            .collect();
        if !marked.is_empty() {
            let mut stdout = io::stdout().lock();
            let _ = stdout.write_all(format_forbid_only(&marked).as_bytes());
            let _ = stdout.flush();
            return ExitCode::from(1);
        }
    }
    let only_marked = discovered
        .iter()
        .flat_map(|suite| suite.cases.iter())
        .any(|case| case.only && !case.skip);
    let filter = options.filter.as_deref().unwrap_or("");
    let runs_case = |case: &DiscoveredTest| !case.skip && (!only_marked || case.only);
    if options.list {
        let mut stdout = io::stdout().lock();
        for case in discovered
            .iter()
            .flat_map(|suite| suite.cases.iter())
            .filter(|case| case.name.contains(filter) && runs_case(case))
        {
            let _ = writeln!(stdout, "{}", case.name);
        }
        let _ = stdout.flush();
        return ExitCode::SUCCESS;
    }

    let started = Instant::now();
    #[allow(clippy::cast_possible_wrap)]
    let seed_i32 = seed as i32;
    let run_options = TestRunOptions {
        skip_groups: &[],
        filter: options.filter.as_deref(),
        only_mode: if only_marked {
            OnlyMode::ForceOnly
        } else {
            OnlyMode::Auto
        },
        default_timeout_ms: options.timeout,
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
                    kind: None,
                    message: None,
                });
            }
            continue;
        }
        let results = match run_discovered_suite(suite, lowered, seed_i32, run_options) {
            Ok(results) => results,
            Err(code) => return code,
        };
        push_suite_results(results, &mut ran, &mut skipped);
    }
    let elapsed_ms = started.elapsed().as_millis();
    emit_report(&ran, &skipped, seed, options, global, elapsed_ms)
}

fn run_discovered_suite(
    suite: &DiscoveredSuite<'_>,
    lowered: &lower::LoweredProgram,
    seed_i32: i32,
    run_options: TestRunOptions<'_>,
) -> Result<Vec<TestCaseResult>, ExitCode> {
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
    let results = match run_res {
        Ok(TestRunOutcome::Completed(results)) => results,
        Ok(TestRunOutcome::ForbiddenOnly(marked)) => {
            let _ = heap.finish();
            let mut stdout = io::stdout().lock();
            let _ = stdout.write_all(format_forbid_only(&marked).as_bytes());
            let _ = stdout.flush();
            return Err(ExitCode::from(1));
        }
        Err(err) => {
            let _ = heap.finish();
            eprintln!("vm test runner error in `{}`: {err}", suite.entry.module);
            return Err(ExitCode::from(1));
        }
    };
    if let Err(leak) = heap.finish() {
        eprintln!("vm memory leak after `{}`: {leak}", suite.entry.module);
        return Err(ExitCode::from(1));
    }
    Ok(results)
}
