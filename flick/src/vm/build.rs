//! `flick build --target vm`: compiles modules to standalone `.fvm` VM images,
//! with `--prepared` also to `.fvb` images that start without preparation, or
//! to self-contained Quickbin executables (`--exe`).

use std::borrow::Cow;
use std::collections::HashMap;
use std::{env, slice, thread};

use flick_backend::ArtifactKind;
use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::iface::{Decl, Interface, Namespace};
use flick_core::ir::memory::Name as MemoryName;
use flick_core::parallel::{drop_apart, parallel};
use flick_core::project::{self, Compilation, Project};
use flick_core::repl::memory_lower::warm_reachable_builtins;
use flick_core::world::{current_world, enter_world};
use flick_vm::image::{ImageError, PreparedImage, VmImage, static_image_of_lowered};
use flick_vm::quickbin::{VmExecTier, pack_quickbin};
use flick_vm::runtime::{Runtime, Service};
use flick_vm::sandbox::SandboxConfig;

use super::descriptor::{parse_exec_tier, parse_sandbox_config};
use super::{RuntimeBinary, extensions, lower, parts};
use crate::artifact::Artifact;
use crate::backends::Selected;
use crate::commands::build::{BuildPlan, Emission};
use crate::sources::FsHost;
use crate::static_areas;
use crate::timings;

fn executable_name(entry_name: &str) -> String {
    format!("flick-{entry_name}{}", env::consts::EXE_SUFFIX)
}

/// Starts reading the built-in modules on another thread for a VM build,
/// which compiles the modules of its project first. Their interfaces are ready.
pub(crate) fn prefetch(backend: &Selected) {
    if !matches!(backend, Selected::Vm) {
        return;
    }
    let world = current_world();
    // a thread that cannot start leaves the work to the first user
    let _ = thread::Builder::new()
        .name("built-in modules".into())
        .spawn(move || {
            enter_world(world);
            warm_reachable_builtins();
        });
}

/// Emits standalone `.fvm` VM image or `--exe` Quickbin artifacts for `compilation`.
pub(crate) fn artifacts(
    project: Option<&Project>,
    compilation: &Compilation,
    output: &BuildPlan,
) -> Emission {
    let tier = match parse_exec_tier(&output.options) {
        Ok(tier) => tier,
        Err(diag) => {
            return Emission {
                artifacts: Vec::new(),
                diagnostics: vec![diag],
            };
        }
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
    if let Some(binary) = &output.options.vm_binary {
        return emit_executables(project, compilation, output, tier, &sandbox, binary);
    }

    let runtime = match super::selected_runtime(&output.options) {
        Ok(runtime) => runtime,
        Err(diag) => {
            return Emission {
                artifacts: vec![],
                diagnostics: vec![diag],
            };
        }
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
                project,
                compilation,
                &roots,
                Some(entry),
                output,
                entry_name,
                runtime,
            ) {
                Ok(artifacts) => built.extend(artifacts),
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
        project,
        compilation,
        &roots,
        None,
        output,
        &file_stem,
        runtime,
    ) {
        Ok(artifacts) => Emission {
            artifacts,
            diagnostics: Vec::new(),
        },
        Err(diagnostic) => Emission {
            artifacts: Vec::new(),
            diagnostics: vec![diagnostic],
        },
    }
}

fn emit_executables(
    project: Option<&Project>,
    compilation: &Compilation,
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
            project,
            compilation,
            slice::from_ref(&entry.clone()),
            Some(entry),
            output,
            binary.runtime,
        ) {
            Ok((bytes, image)) => {
                drop_apart(image);
                bytes
            }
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

fn image_failed(what: &str, err: &ImageError) -> Diagnostic {
    Diagnostic::new(
        codes::P012,
        Severity::Error,
        format!("VM image {what} failed: {err}"),
    )
}

/// The bytes of the file of an image, with the image itself when the whole
/// program was made for it.
fn encode_image(
    project: Option<&Project>,
    compilation: &Compilation,
    roots: &[MemoryName],
    entry: Option<MemoryName>,
    output: &BuildPlan,
    runtime: Runtime,
) -> Result<(Vec<u8>, Option<VmImage>), Diagnostic> {
    let bundled_plugins = if runtime.has(Service::VmPlugins) {
        extensions::bundle(project)?
    } else {
        Vec::new()
    };
    if !output.release {
        let request = parts::Request {
            project,
            compilation,
            roots,
            entry: entry.clone(),
            runtime,
            vm_plugins: bundled_plugins.clone(),
            keeps: output.cacheable,
        };
        let bytes = parts::image(request).map_err(|err| image_failed("encoding", &err))?;
        if let Some(bytes) = bytes {
            return Ok((bytes, None));
        }
    }
    let mut lowered = timings::timed("vm lower & specialize", || {
        lower::lower_for_run(compilation, roots, output.release, false)
    })
    .map_err(|err| super::check::lowering_failed(&err))?;
    super::check::check_lowered(runtime, &lowered, roots, &compilation.modules)?;
    lowered.program.number_files();
    let declarations: Vec<&Interface> = compilation
        .modules
        .iter()
        .map(|m| m.declarations.as_ref())
        .collect();
    let declared: HashMap<_, _> = static_areas::declared(&compilation.modules).collect();
    let areas = (lowered.program.globals.iter())
        .filter_map(|global| {
            let key = (global.name.module.clone(), global.name.name.clone());
            Some((global.name.clone(), *declared.get(&key)?))
        })
        .collect();
    timings::timed("vm image encode", || {
        // one kept from an earlier build is decoded here
        let all: Vec<usize> = (0..compilation.modules.len()).collect();
        let interfaces = parallel(&all, |i| compilation.modules[i].interface.as_ref().clone());
        let image = static_image_of_lowered(lowered.program, interfaces, entry, lowered.root)
            .and_then(|img| img.with_declaration_foreign_schemes(&declarations))
            .map(|img| {
                img.with_vm_plugins(bundled_plugins)
                    .with_static_areas(areas)
            })
            .map_err(|err| image_failed("build", &err))?;
        let bytes = image
            .encode()
            .map_err(|err| image_failed("encoding", &err))?;
        Ok((bytes, Some(image)))
    })
}

/// The image `<stem>.fvm` and, when `prepared`, the same program as the Engine
/// runs it, `<stem>.fvb`.
fn emit_one(
    project: Option<&Project>,
    compilation: &Compilation,
    roots: &[MemoryName],
    entry: Option<MemoryName>,
    output: &BuildPlan,
    stem: &str,
    runtime: Runtime,
) -> Result<Vec<Artifact>, Diagnostic> {
    let (bytes, image) = encode_image(project, compilation, roots, entry, output, runtime)?;
    let object = |extension: &str, contents: Vec<u8>| Artifact {
        path: format!("{stem}.{extension}"),
        contents,
        kind: ArtifactKind::Object,
    };
    let prepared = output.options.flag("prepared").then(|| {
        timings::timed("vm image prepare", || {
            let image = match &image {
                Some(image) => Cow::Borrowed(image),
                None => Cow::Owned(VmImage::decode(&bytes)?),
            };
            PreparedImage::build(&image).and_then(|prepared| prepared.encode())
        })
    });
    let mut artifacts = vec![object("fvm", bytes)];
    if let Some(bytes) = prepared {
        let bytes = bytes.map_err(|err| {
            Diagnostic::new(
                codes::P012,
                Severity::Error,
                format!("cannot prepare the VM image: {err}"),
            )
        })?;
        artifacts.push(object("fvb", bytes));
    }
    drop_apart(image);
    Ok(artifacts)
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
