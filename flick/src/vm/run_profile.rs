//! Opt-in VM profile recording for `flick run --target vm --record-profile <path>` (`#2565`).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use flick_core::build;
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::ir::memory::Name as MemoryName;
use flick_core::ir::vm_profile::{collect_modules_sites, compute_modules_body_hashes};
use flick_core::project::Compiled;
use flick_core::source::SourceMap;
use flick_vm::engine::{
    NativeAccel, ProfileRecordConfig, execute_main_program_recording_profile,
    execute_rooted_main_program_recording_profile,
};
use flick_vm::reference::{Heap, HostMode};

use super::run::prepare_failure;
use super::run_image::StdioConsoleSink;
use super::signals::{finish_signalled, interruptible};
use super::{VmTier, lower};
use crate::args::{GlobalArguments, RunArguments};
use crate::report;
use crate::sources::FsHost;

/// Returns the resolved output path if `--record-profile <path>` was requested.
pub(super) fn requested_path(host: &FsHost, options: &RunArguments) -> Option<PathBuf> {
    let raw = options
        .backend_options
        .get("record-profile")
        .and_then(|vals| vals.last())
        .filter(|s| !s.is_empty())?;
    let path = PathBuf::from(raw);
    Some(if path.is_absolute() {
        path
    } else {
        host.cwd.join(path)
    })
}

/// Runs the lowered program with opt-in VM profile recording enabled and writes
/// the canonical CBOR `flick.vm-profile` v1 artifact to `output_path`.
#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "bridges compiled typed IR hashes, lowered program, and CLI options into VM recorder"
)]
pub(super) fn execute_recording(
    output_path: &Path,
    tier: VmTier,
    release: bool,
    compiled_modules: &[Compiled],
    lowered: &lower::LoweredProgram,
    entry: &MemoryName,
    options: &RunArguments,
    sources: &SourceMap,
    global: &GlobalArguments,
) -> ExitCode {
    let native_accel = match tier {
        VmTier::Reference => {
            let diag = Diagnostic::new(
                codes::P012,
                Severity::Error,
                "`--record-profile` requires the Engine VM tier (`--tier engine`); \
                 use `--native off` for full bytecode counter coverage",
            );
            report::render(global, sources, &[diag]);
            return ExitCode::from(2);
        }
        VmTier::Engine => NativeAccel::Disabled,
        VmTier::EngineNative => NativeAccel::Enabled,
    };

    let all_ir_modules = compiled_modules
        .iter()
        .map(|c| c.ir.as_ref())
        .chain(build::builtin_modules().iter());
    let ir_body_hashes = compute_modules_body_hashes(all_ir_modules.clone());
    let ir_sites = collect_modules_sites(all_ir_modules);

    let mut config = ProfileRecordConfig::for_entry(entry);
    env!("CARGO_PKG_VERSION").clone_into(&mut config.compiler_version);
    config.release_ir = release;
    config.ir_body_hashes = ir_body_hashes;
    config.ir_sites = ir_sites;
    if let Some(label) = options
        .backend_options
        .get("profile-label")
        .and_then(|vals| vals.last())
        .filter(|s| !s.is_empty())
    {
        config.provenance_label.clone_from(label);
    }

    let mut heap = Heap::new();
    let mut console_sink = StdioConsoleSink;
    let program_args = options.args.clone();
    let (result, signal) = interruptible(|| match &lowered.root {
        Some(root) => execute_rooted_main_program_recording_profile(
            &mut heap,
            &lowered.program,
            entry,
            root,
            u64::MAX,
            HostMode::LiveOs,
            program_args,
            Some(&mut console_sink),
            native_accel,
            &config,
        ),
        None => execute_main_program_recording_profile(
            &mut heap,
            &lowered.program,
            entry,
            u64::MAX,
            HostMode::LiveOs,
            program_args,
            Some(&mut console_sink),
            native_accel,
            &config,
        ),
    });

    let (exec_report, profile) = match result {
        Ok(pair) => pair,
        Err(err) => return prepare_failure(&err, sources, global),
    };

    let cbor = match profile.to_cbor() {
        Ok(bytes) => bytes,
        Err(err) => {
            let diag = Diagnostic::new(
                codes::P012,
                Severity::Error,
                format!("cannot encode VM profile: {err}"),
            );
            report::render(global, sources, &[diag]);
            return ExitCode::from(1);
        }
    };
    if let Some(parent) = output_path.parent()
        && !parent.as_os_str().is_empty()
        && let Err(err) = fs::create_dir_all(parent)
    {
        let diag = Diagnostic::new(
            codes::P012,
            Severity::Error,
            format!(
                "cannot create directory `{}` for `--record-profile`: {err}",
                parent.display()
            ),
        );
        report::render(global, sources, &[diag]);
        return ExitCode::from(1);
    }
    if let Err(err) = fs::write(output_path, &cbor) {
        let diag = Diagnostic::new(
            codes::P012,
            Severity::Error,
            format!("cannot write VM profile `{}`: {err}", output_path.display()),
        );
        report::render(global, sources, &[diag]);
        return ExitCode::from(1);
    }
    if global.verbose {
        let digest = profile.canonical_digest_sha256();
        eprintln!(
            "VM profile written to {} ({} bytes, {} functions, {} native bypasses, sha256={})",
            output_path.display(),
            cbor.len(),
            profile.entries.len(),
            profile.header.coverage_gaps.bypassed_functions.len(),
            digest
        );
    }

    finish_signalled(&mut heap, exec_report, signal)
}
