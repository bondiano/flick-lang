//! `flick test`: builds the project with its test root into `.flick/test/`
//! through the selected target backend and runs its test launch.
//! With `--watch`, a change of a source file stops the run (closing the
//! runner's stdin: every running test closes its scope) and starts the next
//! one after it.

use std::io;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, ExitCode, ExitStatus};
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::artifact::{Artifact, resolve_root, validate_root};
use flick_backend::Verb;
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::project::{self, ModuleCache};
use flick_core::source::SourceMap;
use tracing::debug;

use super::build::{BuildPlan, Purpose, artifacts, publish_artifacts, release, target_override};
use super::check::select;
use super::watch::Watcher;
use crate::args::{GlobalArguments, Reporter, TestArguments};
use crate::backends::options::{self, ResolvedOptions};
use crate::backends::{self, Selected};
use crate::cache::Said;
use crate::package_cache;
use crate::progress::{Mode, Progress};
use crate::sources::FsHost;
use crate::{builtins, cache, child, report, sources, timings, vm};
use flick_core::build::Extras;

mod cached;
mod reads;
mod runner;
pub(super) mod verdict;
use cached::cached_prepare;
use runner::{Runner, runner_command, start};
use verdict::Build;

/// Where the test build goes, inside the project.
const OUT_DIR: &str = ".flick/test";

/// The events of what the tests write to stderr.
const STDERR: &str = "application-stderr";

fn is_vm_test(options: &TestArguments, global: &GlobalArguments) -> bool {
    if vm::is_vm_target(options.target.as_deref(), None) {
        return true;
    }
    let host = FsHost::new();
    let explicit = global.project.as_deref().map(Path::new);
    let project = project::discover(&host, &mut SourceMap::default(), &host.cwd, explicit)
        .ok()
        .flatten();
    vm::is_vm_target(options.target.as_deref(), project.as_ref())
}

pub fn test(options: &TestArguments, global: &GlobalArguments) -> ExitCode {
    if is_vm_test(options, global) {
        return vm::test(options, global);
    }
    if options.watch {
        return watch(options, global);
    }
    let runner = match prepare(options, global, None) {
        Ok(runner) => runner,
        Err(code) => return ExitCode::from(code),
    };
    let signals = child::signals();
    let mut command = match runner_command(&runner, options, global, false) {
        Ok(command) => command,
        Err(why) => {
            report::render(global, &SourceMap::default(), &[backends::failure(why)]);
            return ExitCode::from(2);
        }
    };
    let ended = if options.list {
        child::spawn(&mut command, global, STDERR).and_then(|r| r.wait(&signals))
    } else {
        run(&runner.build, &mut command, options, global, &signals)
    };
    match ended {
        Ok(status) => ExitCode::from(child::code(status)),
        Err(err) => {
            eprintln!("error: cannot run `{}`: {err}", runner.display());
            ExitCode::from(2)
        }
    }
}

/// Runs the tests, or shows the run that passed with all the same inputs.
fn run(
    build: &Build,
    command: &mut Command,
    options: &TestArguments,
    global: &GlobalArguments,
    signals: &AtomicUsize,
) -> io::Result<ExitStatus> {
    let key = match build.key(command, options, global) {
        Ok(key) => key,
        Err(why) => {
            debug!(rerun = %why);
            return child::spawn(command, global, STDERR)?.wait(signals);
        }
    };
    if !options.no_cache && build.replay(&key, global, mode(options, global)) {
        return Ok(ExitStatus::default());
    }
    let (status, written) = child::record(command, global, STDERR, signals)?;
    // an input that changed meanwhile may not be the one the tests read
    let unchanged = build.key(command, options, global).as_ref() == Ok(&key);
    if status.success() && signals.load(Ordering::Relaxed) == 0 && unchanged {
        build.passed(&key, &written);
    } else {
        build.failed(&key);
    }
    Ok(status)
}

/// How the phases are shown: a JSON report stands alone.
fn mode(options: &TestArguments, global: &GlobalArguments) -> Mode {
    if matches!(options.reporter, Reporter::Json) {
        Mode::Hidden
    } else {
        Mode::for_cli(global)
    }
}

/// Builds the test run and writes its runner.
#[allow(clippy::too_many_lines)]
fn prepare(
    options: &TestArguments,
    global: &GlobalArguments,
    modules: Option<&mut ModuleCache>,
) -> Result<Runner, u8> {
    let progress = Progress::new(mode(options, global));
    let mut sources = SourceMap::default();
    let host = FsHost::new();
    let fail = |sources: &SourceMap, diagnostics: Vec<Diagnostic>| {
        let code = report::code(&diagnostics).max(1);
        report::render(global, sources, &diagnostics);
        Err(code)
    };
    progress.stage("Resolving project");
    let (project, roots) = match select(&host, &mut sources, global.project.as_deref(), &[]) {
        Ok(selected) => selected,
        Err(diagnostic) => {
            drop(progress);
            return fail(&sources, vec![diagnostic]);
        }
    };
    let Some(project) = project else {
        return Err(1);
    };
    // the test companions beside the sources, which only this command runs
    let mut roots = roots;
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
    let mut selected = wanted.clone();
    selected.sort();
    selected.dedup();
    let (backend, choice, target_overridden) =
        match Selected::load_target(&host, Some(&project), options.target.as_deref()) {
            Ok(loaded) => loaded,
            Err(diagnostic) => {
                drop(progress);
                return fail(&sources, vec![diagnostic]);
            }
        };
    let descriptor = backend.descriptor();
    let resolved = match &descriptor {
        Some(descriptor) => match options::resolve(
            descriptor,
            Verb::Test,
            Some(&project),
            &options.backend_options,
        ) {
            Ok(resolved) => resolved.with_cli_fuel(options.backend_fuel),
            Err(diagnostics) => {
                drop(progress);
                return fail(&sources, diagnostics);
            }
        },
        None => ResolvedOptions::default(),
    };
    let stages_by_class = options::stages_by_class(descriptor.as_ref(), &resolved);
    if let Some(problem) = backends::check_runtime(&project, &backend, &resolved) {
        drop(progress);
        return fail(&sources, vec![problem]);
    }
    let identity = backend.cache_identity(&resolved);
    let settings = format!(
        "test {:?} {} {:?} {} {} {identity}",
        selected,
        choice.short(),
        release(options.profile, Some(&project.config.build)),
        options.no_native_overrides,
        resolved.cache_key(),
    );
    let key = cache::key(
        &project,
        &roots,
        &settings,
        options.target.as_deref(),
        &resolved,
    );
    let out = resolve_root(&project.root, &project.root.join(OUT_DIR));
    if let Err(why) = validate_root(&out) {
        drop(progress);
        return fail(
            &sources,
            vec![Diagnostic::new(codes::P013, Severity::Error, why)],
        );
    }
    progress.stage("Checking test cache");
    let refused = |diagnostics: &[Diagnostic]| {
        diagnostics.iter().any(|d| {
            d.severity == Severity::Error
                || (global.warnings_as_errors && d.severity == Severity::Warning)
        })
    };
    if let Some((runner, said)) =
        cached_prepare(&mut sources, &project, &key, &out, &progress, &backend)
    {
        drop(progress);
        report::render(global, &sources, &said);
        return if refused(&said) {
            Err(report::code(&said).max(1))
        } else {
            Ok(runner)
        };
    }
    progress.stage("Preparing compiler");
    if let Err(diagnostic) = builtins::prepare_to_lower(stages_by_class) {
        drop(progress);
        return fail(&sources, vec![diagnostic]);
    }
    progress.stage("Compiling Flick modules");
    let mut override_cfg = target_override(
        &backend,
        &choice,
        target_overridden,
        &resolved,
        stages_by_class,
        true,
        wanted.clone(),
    );
    override_cfg.skip_backend_check_target = true;
    override_cfg.disable_native_overrides = options.no_native_overrides;
    let (mut diagnostics, mut compilation) = package_cache::compile_for(
        &host,
        &mut sources,
        Some(&project),
        &roots,
        Some(&override_cfg),
        modules,
    );
    super::build::hooks::ir(Some(&project), &mut compilation, &mut diagnostics);
    let progress = if diagnostics.is_empty() {
        progress
    } else {
        drop(progress);
        report::render(global, &sources, &diagnostics);
        if refused(&diagnostics) {
            return Err(report::code(&diagnostics).max(1));
        }
        Progress::new(mode(options, global))
    };
    let suites: Vec<String> = compilation
        .modules
        .iter()
        .filter(|m| m.test && m.interface.outline().exports_value("tests"))
        .filter(|m| wanted.is_empty() || wanted.contains(&m.path))
        .filter(|m| compilation.module_available(&m.name))
        .map(|m| m.name.clone())
        .collect();
    let output = BuildPlan {
        purpose: Purpose::Test,
        backend: backend.clone(),
        target: choice.short().to_owned(),
        target_overridden,
        options: resolved.clone(),
        inspect_module: None,
        out_dir: out.clone(),
        entries: Vec::new(),
        typescript: false,
        stages_by_class,
        suites,
        extras: Extras {
            rt: stages_by_class,
            ..Extras::default()
        },
        release: release(options.profile, Some(&project.config.build)),
        cacheable: false,
    };
    progress.stage("Emitting backend output");
    let mut emitted = artifacts(&host, &mut sources, Some(&project), &compilation, &output);
    if global.warnings_as_errors {
        emitted.diagnostics = report::promote(&emitted.diagnostics);
    }
    publish_artifacts(&output, &mut emitted, &progress, Some(&project.root));
    let progress = if emitted.diagnostics.is_empty() {
        progress
    } else {
        drop(progress);
        report::render(global, &sources, &emitted.diagnostics);
        if refused(&emitted.diagnostics) {
            return Err(report::code(&emitted.diagnostics).max(1));
        }
        Progress::new(mode(options, global))
    };
    let read = (&roots[..], &*host.cwd, &sources);
    let store = |artifacts: &[Artifact]| {
        let now = cache::key(
            &project,
            &roots,
            &settings,
            options.target.as_deref(),
            &resolved,
        );
        let said = Said::new(&sources, diagnostics.iter().chain(&emitted.diagnostics));
        said.is_some_and(|said| {
            cache::store_built(
                &project,
                read,
                options.target.as_deref(),
                &key,
                &now,
                (artifacts, &said),
            )
        })
    };
    store(&emitted.artifacts);
    drop(progress);
    let reads = if stages_by_class || choice.short() == "go" {
        reads::of(&compilation, &output.suites, stages_by_class)
    } else {
        Err("this target runs the tests on a host library".to_owned())
    };
    let build = Build::compiled(&project, &key, reads, &emitted.artifacts);
    Ok(Runner::component(out, &backend, build))
}

/// Stops a run: closing its stdin lets every running test close its scope,
/// and the wait returns only once the runner has exited.
fn stop(child: &mut Child) {
    drop(child.stdin.take());
    let _ = child.wait();
}

fn watch(options: &TestArguments, global: &GlobalArguments) -> ExitCode {
    let mut watcher = Watcher::of_project(global, false);
    // what the runs of this session compiled: a change compiles what it reaches
    let mut modules = ModuleCache::default();
    loop {
        let before = watcher.settled();
        let prepared = prepare(options, global, Some(&mut modules));
        // each run reports its build, before its tests start
        timings::report(global, timings::Status::of(prepared.is_ok()));
        let mut child = prepared
            .ok()
            .and_then(|runner| start(&runner, options, global, true).ok());
        while !watcher.changed(&before) {
            watcher.pause();
        }
        if let Some(child) = &mut child {
            stop(child);
        }
        timings::discard();
        println!("\n— a file changed: running the tests again —\n");
    }
}
