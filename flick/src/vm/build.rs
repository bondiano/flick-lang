//! `flick build --target vm`: compiles modules to standalone `.fvm` VM images
//! or self-contained Quickbin executables (`--exe`).

use std::{env, slice};

use flick_backend::ArtifactKind;
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::iface::{Decl, Interface, Namespace};
use flick_core::ir::memory::Name as MemoryName;
use flick_core::project::{self, Compilation, Project};
use flick_vm::image::{ImagePlugin, build_static_image};
use flick_vm::quickbin::{VmExecTier, pack_quickbin};
use flick_vm::runtime::{Runtime, Service};
use flick_vm::sandbox::{CapabilitySet, SandboxConfig};

use super::descriptor::{parse_exec_tier, parse_sandbox_config};
use super::{RuntimeBinary, extensions, lower};
use crate::artifact::Artifact;
use crate::commands::build::{BuildPlan, Emission};
use crate::sources::FsHost;
use crate::timings;

fn executable_name(entry_name: &str) -> String {
    format!("flick-{entry_name}{}", env::consts::EXE_SUFFIX)
}

/// Emits standalone `.fvm` VM image or `--exe` Quickbin artifacts for `compilation`.
pub(crate) fn artifacts(
    project: Option<&Project>,
    compilation: &Compilation,
    output: &BuildPlan,
) -> Emission {
    let tier = match parse_exec_tier(&output.options) {
        Ok(tier) => tier,
        Err(diag) => return refused(diag),
    };
    let sandbox = match parse_sandbox_config(&output.options) {
        Ok(config) => config,
        Err(diagnostics) => {
            return Emission {
                artifacts: Vec::new(),
                diagnostics,
            };
        }
    };
    let interfaces: Vec<Interface> = compilation
        .modules
        .iter()
        .map(|m| m.interface.clone())
        .collect();

    let shipped = match shipped(project, output) {
        Ok(shipped) => shipped,
        Err(diagnostic) => return refused(diagnostic),
    };

    if let Some(binary) = &output.options.vm_binary {
        return emit_executables(compilation, &interfaces, output, tier, &sandbox, binary);
    }

    let runtime = match super::selected_runtime(&output.options) {
        Ok(runtime) => runtime,
        Err(diag) => return refused(diag),
    };

    if !output.entries.is_empty() {
        let mut built = Vec::with_capacity(output.entries.len());
        for (entry_name, entry_module) in &output.entries {
            let entry = MemoryName::new(entry_module, "main");
            let mut roots = vec![entry.clone()];
            // a pinned image also holds the values `run --code` may call
            if output.options.get("store").is_some() {
                roots.extend(exported_values(compilation, Some(entry_module)));
            }
            match emit_one(
                compilation,
                &interfaces,
                &roots,
                Some(entry.clone()),
                output.release,
                &format!("{entry_name}.fvm"),
                runtime,
                &shipped,
            ) {
                Ok(artifact) => built.push(artifact),
                Err(diagnostic) => {
                    return Emission {
                        artifacts: Vec::new(),
                        diagnostics: vec![diagnostic],
                    };
                }
            }
        }
        return Emission {
            artifacts: built,
            diagnostics: Vec::new(),
        };
    }

    // Library project or standalone file without `main`: emit one `.fvm` image
    // containing all compiled user module interfaces and exported value roots.
    let roots = library_roots(compilation);
    let file_stem = library_image_stem(project, compilation);
    match emit_one(
        compilation,
        &interfaces,
        &roots,
        None,
        output.release,
        &format!("{file_stem}.fvm"),
        runtime,
        &shipped,
    ) {
        Ok(artifact) => Emission {
            artifacts: vec![artifact],
            diagnostics: Vec::new(),
        },
        Err(diagnostic) => Emission {
            artifacts: Vec::new(),
            diagnostics: vec![diagnostic],
        },
    }
}

/// The VM plugins the packages of `project` ship, which only a plain image
/// for a runtime that links them can carry.
fn shipped(project: Option<&Project>, output: &BuildPlan) -> Result<Vec<ImagePlugin>, Diagnostic> {
    let shipped = extensions::shipped(project)?;
    if shipped.is_empty() {
        return Ok(shipped);
    }
    if output.options.vm_binary.is_some() {
        extensions::refuse(&shipped, "`--exe`")?;
    }
    // a pin records no contract for a plugin's binding
    if output.options.get("store").is_some() {
        extensions::refuse(&shipped, "a `--store` build")?;
    }
    let runtime = super::selected_runtime(&output.options)?;
    if !runtime.has(Service::VmPlugins) {
        let route = format!("the runtime `{}`", runtime.distribution);
        extensions::refuse(&shipped, &route)?;
    }
    Ok(shipped)
}

fn refused(diagnostic: Diagnostic) -> Emission {
    Emission {
        artifacts: Vec::new(),
        diagnostics: vec![diagnostic],
    }
}

fn emit_executables(
    compilation: &Compilation,
    interfaces: &[Interface],
    output: &BuildPlan,
    tier: VmExecTier,
    sandbox: &SandboxConfig,
    binary: &RuntimeBinary,
) -> Emission {
    if output.entries.is_empty() {
        return Emission {
            artifacts: Vec::new(),
            diagnostics: vec![Diagnostic::new(
                codes::P012,
                Severity::Error,
                "`flick build --target vm --exe` builds a standalone application executable, \
                 which requires an entry module exposing `main`",
            )],
        };
    }
    let mut built = Vec::with_capacity(output.entries.len());
    for (entry_name, entry_module) in &output.entries {
        let entry = MemoryName::new(entry_module, "main");
        let image_bytes = match encode_image(
            compilation,
            interfaces,
            slice::from_ref(&entry),
            Some(entry.clone()),
            output.release,
            binary.runtime,
            &[],
        ) {
            Ok(bytes) => bytes,
            Err(diagnostic) => {
                return Emission {
                    artifacts: Vec::new(),
                    diagnostics: vec![diagnostic],
                };
            }
        };
        let exe_bytes = match pack_quickbin(&binary.bytes, &image_bytes, tier, sandbox) {
            Ok(bytes) => bytes,
            Err(err) => {
                return Emission {
                    artifacts: Vec::new(),
                    diagnostics: vec![Diagnostic::new(
                        codes::P012,
                        Severity::Error,
                        format!(
                            "`flick-vm` runtime binary at `{}` is incompatible with this compiler: {err}",
                            binary.path.display()
                        ),
                    )],
                };
            }
        };
        built.push(Artifact {
            path: executable_name(entry_name),
            contents: exe_bytes,
            kind: ArtifactKind::Executable,
        });
    }
    Emission {
        artifacts: built,
        diagnostics: Vec::new(),
    }
}

fn encode_image(
    compilation: &Compilation,
    interfaces: &[Interface],
    roots: &[MemoryName],
    entry: Option<MemoryName>,
    release: bool,
    runtime: Runtime,
    shipped: &[ImagePlugin],
) -> Result<Vec<u8>, Diagnostic> {
    let lowered = timings::timed("vm lower & specialize", || {
        lower::lower_for_run(compilation, roots, release, false)
    })
    .map_err(|err| {
        Diagnostic::new(
            codes::P012,
            Severity::Error,
            format!("VM lowering failed: {err}"),
        )
    })?;
    super::check::check_lowered(runtime, &lowered, roots, &compilation.modules)?;
    // an embedder links its own plugins to an image that carries none
    if !shipped.is_empty() {
        let interfaces = || extensions::declarations(&compilation.modules);
        extensions::link(shipped, interfaces, &lowered.program, CapabilitySet::all())?;
    }
    let declarations: Vec<&Interface> = compilation
        .modules
        .iter()
        .map(|m| m.declarations.as_ref())
        .collect();
    timings::timed("vm image encode", || {
        let image = build_static_image(lowered.program, interfaces.to_vec(), entry, lowered.root)
            .and_then(|img| img.with_declaration_foreign_schemes(&declarations))
            .and_then(|img| img.with_plugins(shipped.to_vec()))
            .map_err(|err| {
                Diagnostic::new(
                    codes::P012,
                    Severity::Error,
                    format!("VM image build failed: {err}"),
                )
            })?;
        image.encode().map_err(|err| {
            Diagnostic::new(
                codes::P012,
                Severity::Error,
                format!("VM image encoding failed: {err}"),
            )
        })
    })
}

#[expect(clippy::too_many_arguments, reason = "VM image artifact inputs")]
fn emit_one(
    compilation: &Compilation,
    interfaces: &[Interface],
    roots: &[MemoryName],
    entry: Option<MemoryName>,
    release: bool,
    path: &str,
    runtime: Runtime,
    shipped: &[ImagePlugin],
) -> Result<Artifact, Diagnostic> {
    let bytes = encode_image(
        compilation,
        interfaces,
        roots,
        entry,
        release,
        runtime,
        shipped,
    )?;
    Ok(Artifact {
        path: path.to_owned(),
        contents: bytes,
        kind: ArtifactKind::Object,
    })
}

fn library_image_stem(project: Option<&Project>, compilation: &Compilation) -> String {
    let raw = project
        .and_then(|p| project::project_name(&FsHost::new(), p))
        .or_else(|| (compilation.modules.len() == 1).then(|| compilation.modules[0].name.clone()))
        .unwrap_or_else(|| "library".to_owned());
    let sanitized: String = raw
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '-' || c == '_' || c == '.' {
                c
            } else {
                '_'
            }
        })
        .collect();
    if sanitized.is_empty() || sanitized.starts_with('.') {
        "library".to_owned()
    } else {
        sanitized
    }
}

pub(super) fn library_roots(compilation: &Compilation) -> Vec<MemoryName> {
    exported_values(compilation, None)
}

/// The values `module` defines and exports, or every compiled module when `None`.
pub(super) fn exported_values(compilation: &Compilation, module: Option<&str>) -> Vec<MemoryName> {
    let mut roots = Vec::new();
    let modules = (compilation.modules.iter())
        .filter(|compiled| module.is_none_or(|name| compiled.name == name));
    for module in modules {
        for export in &module.interface.exports {
            if export.entity.namespace == Namespace::Value
                && export.entity.module == module.name
                && matches!(export.decl, Decl::Let)
            {
                roots.push(MemoryName::new(&module.name, &export.entity.name));
            }
        }
    }
    roots
}
