//! `flick test`: builds the project with its test root into `.flick/test/`
//! through the selected target backend and runs its test launch.
//! With `--watch`, a change of a source file stops the run (closing the
//! runner's stdin: every running test closes its scope) and starts the next
//! one after it.

use std::path::{Path, PathBuf};
use std::process::{Child, ExitCode};
use std::thread;
use std::time::Duration;

use crate::artifact::{Artifact, resolve_root, validate_root};
use flick_backend::Verb;
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::project::{self, ModuleCache};
use flick_core::source::SourceMap;

use super::build::{BuildPlan, Purpose, artifacts, publish_artifacts, release, target_override};
use super::check::select;
use super::watch::{settled_snapshot, watch_snapshot, watched};
use crate::args::{GlobalArguments, Reporter, TestArguments};
use crate::backends::options::{self, ResolvedOptions};
use crate::backends::{self, Selected};
use crate::package_cache;
use crate::progress::{Mode, Progress};
use crate::sources::FsHost;
use crate::{builtins, cache, child, report, sources, timings, vm};
use flick_core::build::Extras;

mod cached;
mod runner;
use cached::cached_prepare;
use runner::{Runner, runner_command, start};

/// Where the test build goes, inside the project.
const OUT_DIR: &str = ".flick/test";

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
    match child::spawn(&mut command, global, "application-stderr").and_then(|r| r.wait(&signals)) {
        Ok(status) => ExitCode::from(child::code(status)),
        Err(err) => {
            eprintln!("error: cannot run `{}`: {err}", runner.display());
            ExitCode::from(2)
        }
    }
}

/// Builds the test run and writes its runner.
#[allow(clippy::too_many_lines)]
fn prepare(
    options: &TestArguments,
    global: &GlobalArguments,
    modules: Option<&mut ModuleCache>,
) -> Result<Runner, u8> {
    let progress = Progress::new(if matches!(options.reporter, Reporter::Json) {
        Mode::Hidden
    } else {
        Mode::for_cli(global)
    });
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
    if let Some(runner) = cached_prepare(&project, &key, &out, &progress, &backend) {
        return Ok(runner);
    }
    progress.stage("Preparing compiler");
    if let Err(diagnostic) = builtins::prepare_in(stages_by_class) {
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
    let errors = diagnostics.iter().any(|d| {
        d.severity == Severity::Error
            || (global.warnings_as_errors && d.severity == Severity::Warning)
    });
    let progress = if diagnostics.is_empty() {
        progress
    } else {
        drop(progress);
        report::render(global, &sources, &diagnostics);
        if errors {
            return Err(report::code(&diagnostics).max(1));
        }
        Progress::new(if matches!(options.reporter, Reporter::Json) {
            Mode::Hidden
        } else {
            Mode::for_cli(global)
        })
    };
    let suites: Vec<String> = compilation
        .modules
        .iter()
        .filter(|m| m.test && m.interface.exports_value("tests"))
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
        if emitted.diagnostics.iter().any(|d| {
            d.severity == Severity::Error
                || (global.warnings_as_errors && d.severity == Severity::Warning)
        }) {
            return Err(report::code(&emitted.diagnostics).max(1));
        }
        Progress::new(if matches!(options.reporter, Reporter::Json) {
            Mode::Hidden
        } else {
            Mode::for_cli(global)
        })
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
        diagnostics.is_empty()
            && emitted.diagnostics.is_empty()
            && cache::store_built(
                &project,
                read,
                options.target.as_deref(),
                &key,
                &now,
                artifacts,
            )
    };
    store(&emitted.artifacts);
    drop(progress);
    Ok(Runner::component(out, &backend))
}

/// Stops a run: closing its stdin lets every running test close its scope,
/// and the wait returns only once the runner has exited.
fn stop(child: &mut Child) {
    drop(child.stdin.take());
    let _ = child.wait();
}

fn watch(options: &TestArguments, global: &GlobalArguments) -> ExitCode {
    let paths = watched(global);
    // what the runs of this session compiled: a change compiles what it reaches
    let mut modules = ModuleCache::default();
    loop {
        let before = settled_snapshot(&paths);
        let prepared = prepare(options, global, Some(&mut modules));
        // each run reports its build, before its tests start
        timings::report(global);
        let mut child = prepared
            .ok()
            .and_then(|runner| start(&runner, options, global, true).ok());
        while watch_snapshot(&paths) == before {
            thread::sleep(Duration::from_millis(200));
        }
        if let Some(child) = &mut child {
            stop(child);
        }
        timings::discard();
        println!("\n— a file changed: running the tests again —\n");
    }
}
