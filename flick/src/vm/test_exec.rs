//! Per-suite preparation, test discovery, and execution across VM tiers for
//! `flick test --target vm` and the REPL's `:test`.

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::ir::memory::Name as MemoryName;
use flick_core::source::{FileId, SourceMap, Span};
use flick_vm::engine::{self, native};
use flick_vm::plugins::Linked;
use flick_vm::reference::{
    DiscoveredTest, Error, Heap, HostMode, TestRunOptions, TestRunOutcome,
    discover_tests_program_with_host, discover_tests_with_plugins,
    execute_tests_program_with_options, execute_tests_with_plugins,
};
use flick_vm::sandbox::CapabilitySet;

use super::test::TestError;
use super::{VmTier, lower};
use crate::args::TestArguments;

pub(super) enum PreparedSuite {
    Reference,
    Engine(Box<engine::Prepared>),
    EngineNative(native::Prepared),
}

pub(super) struct DiscoveredSuite<'a> {
    pub(super) entry: &'a MemoryName,
    pub(super) prepared: PreparedSuite,
    pub(super) cases: Vec<DiscoveredTest>,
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

fn prepare_suite(
    tier: VmTier,
    plugins: Option<&Linked>,
    lowered: &lower::LoweredProgram,
    entry: &MemoryName,
    sources: &SourceMap,
) -> Result<PreparedSuite, TestError> {
    match tier {
        VmTier::Reference => Ok(PreparedSuite::Reference),
        VmTier::Engine => {
            let image = match plugins {
                Some(plugins) => engine::prepare_with_plugins(
                    &lowered.program,
                    entry,
                    lowered.root.as_ref(),
                    plugins,
                ),
                None => match lowered.root.as_ref() {
                    Some(root) => engine::prepare_rooted(&lowered.program, entry, root),
                    None => engine::prepare(&lowered.program, entry),
                },
            };
            Ok(PreparedSuite::Engine(Box::new(
                image.map_err(|err| prepare_error(&err, sources))?,
            )))
        }
        VmTier::EngineNative => {
            let image = match plugins {
                Some(plugins) => native::prepare_with_plugins(
                    &lowered.program,
                    entry,
                    lowered.root.as_ref(),
                    plugins,
                ),
                None => match lowered.root.as_ref() {
                    Some(root) => native::prepare_rooted(&lowered.program, entry, root),
                    None => native::prepare(&lowered.program, entry),
                },
            };
            Ok(PreparedSuite::EngineNative(
                image.map_err(|err| prepare_error(&err, sources))?,
            ))
        }
    }
}

pub(super) fn discover_suites<'a>(
    tier: VmTier,
    capabilities: CapabilitySet,
    plugins: Option<&Linked>,
    lowered: &lower::LoweredProgram,
    entries: &'a [MemoryName],
    options: &TestArguments,
    sources: &SourceMap,
) -> Result<Vec<DiscoveredSuite<'a>>, TestError> {
    let mut discovered = Vec::with_capacity(entries.len());
    for entry in entries {
        let prepared = prepare_suite(tier, plugins, lowered, entry, sources)?;
        let mut heap = Heap::new();
        let cases_res = discover_one_suite(
            &mut heap,
            &prepared,
            capabilities,
            plugins,
            lowered,
            entry,
            options.timeout,
        );
        let cases = match cases_res {
            Ok(cases) => cases,
            Err(err) => {
                let _ = heap.finish();
                return Err(TestError::Runner(format!(
                    "vm test runner error in `{}`: {err}",
                    entry.module
                )));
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

fn discover_one_suite(
    heap: &mut Heap,
    prepared: &PreparedSuite,
    capabilities: CapabilitySet,
    plugins: Option<&Linked>,
    lowered: &lower::LoweredProgram,
    entry: &MemoryName,
    timeout: Option<f64>,
) -> Result<Vec<DiscoveredTest>, Error> {
    match (prepared, plugins) {
        (PreparedSuite::Reference, Some(plugins)) => discover_tests_with_plugins(
            heap,
            &lowered.program,
            entry,
            lowered.root.as_ref(),
            u64::MAX,
            &[],
            timeout,
            HostMode::LiveOs,
            capabilities,
            plugins,
        ),
        (PreparedSuite::Reference, None) => discover_tests_program_with_host(
            heap,
            &lowered.program,
            entry,
            lowered.root.as_ref(),
            u64::MAX,
            &[],
            timeout,
            HostMode::LiveOs,
        ),
        (PreparedSuite::Engine(image), Some(plugins)) => {
            engine::discover_prepared_tests_with_plugins(
                heap,
                image,
                u64::MAX,
                &[],
                timeout,
                HostMode::LiveOs,
                capabilities,
                plugins,
            )
        }
        (PreparedSuite::Engine(image), None) => {
            engine::discover_prepared_tests(heap, image, u64::MAX, &[], timeout, HostMode::LiveOs)
        }
        (PreparedSuite::EngineNative(image), Some(plugins)) => {
            native::discover_prepared_tests_with_plugins(
                heap,
                image,
                u64::MAX,
                &[],
                timeout,
                HostMode::LiveOs,
                capabilities,
                plugins,
            )
        }
        (PreparedSuite::EngineNative(image), None) => {
            native::discover_prepared_tests(heap, image, u64::MAX, &[], timeout, HostMode::LiveOs)
        }
    }
}

pub(super) fn run_discovered_suite(
    suite: &DiscoveredSuite<'_>,
    capabilities: CapabilitySet,
    plugins: Option<&Linked>,
    lowered: &lower::LoweredProgram,
    seed_i32: i32,
    run_options: TestRunOptions<'_>,
) -> Result<TestRunOutcome, TestError> {
    let mut heap = Heap::new();
    let run_res = match (&suite.prepared, plugins) {
        (PreparedSuite::Reference, Some(plugins)) => execute_tests_with_plugins(
            &mut heap,
            &lowered.program,
            suite.entry,
            lowered.root.as_ref(),
            seed_i32,
            u64::MAX,
            run_options,
            HostMode::LiveOs,
            capabilities,
            plugins,
        ),
        (PreparedSuite::Reference, None) => execute_tests_program_with_options(
            &mut heap,
            &lowered.program,
            suite.entry,
            lowered.root.as_ref(),
            seed_i32,
            u64::MAX,
            run_options,
            HostMode::LiveOs,
        ),
        (PreparedSuite::Engine(image), Some(plugins)) => {
            engine::execute_prepared_tests_with_plugins(
                &mut heap,
                image,
                seed_i32,
                u64::MAX,
                run_options,
                HostMode::LiveOs,
                capabilities,
                plugins,
            )
        }
        (PreparedSuite::Engine(image), None) => engine::execute_prepared_tests_with_options(
            &mut heap,
            image,
            seed_i32,
            u64::MAX,
            run_options,
            HostMode::LiveOs,
        ),
        (PreparedSuite::EngineNative(image), Some(plugins)) => {
            native::execute_prepared_tests_with_plugins(
                &mut heap,
                image,
                seed_i32,
                u64::MAX,
                run_options,
                HostMode::LiveOs,
                capabilities,
                plugins,
            )
        }
        (PreparedSuite::EngineNative(image), None) => native::execute_prepared_tests_with_options(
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
            return Err(TestError::Runner(format!(
                "vm test runner error in `{}`: {err}",
                suite.entry.module
            )));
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
