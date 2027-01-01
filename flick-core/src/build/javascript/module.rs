//! Modules, source maps and shared TypeScript outputs of the native build.

#[cfg(feature = "native-project")]
use std::path::{Path, PathBuf};

#[cfg(feature = "native-js")]
use super::super::Backend;
use crate::codegen;
#[cfg(feature = "native-project")]
use crate::codegen::sourcemap;
#[cfg(not(target_arch = "wasm32"))]
use crate::codegen::ts::{Facade, facade_files};
use crate::codegen::ts::{Projection, Typing, declaration_file};
use crate::diagnostics::{Diagnostic, Severity, codes};
#[cfg(feature = "native-js")]
use crate::effects;
#[cfg(feature = "native-project")]
use crate::iface;
use crate::iface::Interface;
#[cfg(not(target_arch = "wasm32"))]
use crate::iface::Namespace;
#[cfg(feature = "native-js")]
use crate::implicit_packages::is_official_package;
#[cfg(feature = "native-js")]
use crate::ir;
#[cfg(feature = "native-project")]
use crate::parallel::parallel;
#[cfg(feature = "native-js")]
use crate::project::Compiled;
#[cfg(feature = "native-project")]
use crate::project::normalize;
#[cfg(feature = "native-project")]
use crate::source::FileId;

use super::super::Artifact;
#[cfg(feature = "native-project")]
use super::super::Settings;
#[cfg(feature = "native-js")]
use super::super::optimized_with_primitives;
#[cfg(feature = "native-project")]
use super::super::specifier;
#[cfg(feature = "native-js")]
use super::{Context, typed_options};

/// The JS, source map, interface and, when asked, `.d.ts` and Promise
/// façade of one module of the build.
#[cfg(feature = "native-js")]
#[cfg_attr(
    not(feature = "native-project"),
    allow(
        clippy::unnecessary_wraps,
        reason = "only native builds publish interfaces"
    )
)]
pub(super) fn compiled_module(
    ctx: &Context,
    module: &Compiled,
    out: &mut Vec<Artifact>,
    diagnostics: &mut Vec<Diagnostic>,
) -> Result<(Vec<String>, Option<ir::Module>), String> {
    // the interface and its summaries come from the reference lowering
    let by_class = ctx.settings.backend == Backend::Rt;
    let optimized = ctx
        .primitives
        .map(|prims| optimized_with_primitives(ctx.modules, module, by_class, prims));
    // Flick's own runtime has `control` arms, and takes what it lacks when it is
    // called: a module binds more than a program uses
    if ctx.settings.backend != Backend::Rt {
        effects::control_on_js(&module.ir, diagnostics);
    }
    let mut imports = Vec::new();
    let ir = optimized.as_ref().unwrap_or(&module.ir);
    let parts = typed_options(ctx, ir, |options| {
        codegen::js_parts(ir, options, ctx.layout)
    });
    for (physical, output) in parts {
        imports.extend(write_js_output(ctx, &(ctx.path)(&physical), output, out));
    }
    let built = ctx
        .published_interfaces
        .get(module.name.as_str())
        .expect("every compiled module has a published interface");
    let typing = Typing {
        interface: ctx.any_interface,
        package: ctx.package,
        foreign: ctx.foreign,
        path: ctx.path,
        rt: ctx.settings.backend == Backend::Rt,
        natives: ctx.natives,
    };
    let own = !module.package.as_deref().is_some_and(is_official_package);
    let (shared, issues) = shared_files(
        &module.name,
        built,
        &typing,
        ctx.settings.extras.dts,
        own && ctx.settings.extras.promise_facade,
    );
    out.extend(shared);
    if own {
        diagnostics.extend(issues);
    }
    #[cfg(feature = "native-project")]
    out.push(Artifact {
        path: format!("{}.iface", module.name.replace('.', "/")),
        contents: iface::write_compact(built)?,
    });
    Ok((imports, optimized))
}

#[cfg(feature = "native-js")]
fn write_js_output(
    ctx: &Context,
    file: &str,
    output: codegen::Output,
    out: &mut Vec<Artifact>,
) -> Vec<String> {
    #[cfg(not(feature = "native-project"))]
    let _ = ctx;
    #[cfg(feature = "native-project")]
    {
        let base = file.rsplit('/').next().unwrap_or(file);
        let source_path = |source: FileId| source_path(ctx.settings, file, source);
        let map = sourcemap::source_map(base, &output, ctx.sources, &source_path);
        out.push(Artifact {
            path: file.to_owned(),
            contents: format!("{}//# sourceMappingURL={base}.map\n", output.code),
        });
        out.push(Artifact {
            path: format!("{file}.map"),
            contents: map,
        });
    }
    #[cfg(not(feature = "native-project"))]
    {
        let path = file.to_owned();
        out.push(Artifact {
            path,
            contents: output.code,
        });
    }
    output.imports
}

/// The `.d.ts` of module `name`, and the exports it refused with why.
pub(super) fn declarations(
    name: &str,
    interfaces: &dyn Fn(&str) -> Option<Interface>,
    package: &dyn Fn(&str) -> Option<String>,
    path: &dyn Fn(&str) -> String,
    foreign: &dyn Fn(&str, &str) -> String,
    rt: bool,
) -> Option<(String, Vec<(String, String)>)> {
    let projection = Projection::for_runtime(name, interfaces, package, rt).shipping(foreign);
    let interface = interfaces(name)?;
    let here = path(name);
    let import = |m: &str| codegen::relative(&here, &path(m));
    Some(declaration_file(&projection, &interface, &import))
}

/// `A/B.d.ts` beside `A/B.js` (or `A/B.ts`).
pub(super) fn dts_path(file: &str) -> String {
    let stem = file.rsplit_once('.').map_or(file, |(s, _)| s);
    format!("{stem}.d.ts")
}

/// The Promise façade of `module`: each exported runtime function that
/// needs no service and whose earlier stages only make closures.
#[cfg(not(target_arch = "wasm32"))]
fn facade(
    module: &str,
    built: &Interface,
    interfaces: &dyn Fn(&str) -> Option<Interface>,
    package: &dyn Fn(&str) -> Option<String>,
    path: &dyn Fn(&str) -> String,
    foreign: &dyn Fn(&str, &str) -> String,
    rt: bool,
) -> Vec<Artifact> {
    // the façade module names the module's own types through an import
    let facade_module = format!("{module}.promise");
    let projection =
        Projection::for_runtime(&facade_module, interfaces, package, rt).shipping(foreign);
    let summaries = built.abi.as_ref().map_or_default(|a| a.values.clone());
    let facades: Vec<Facade> = built
        .exports
        .iter()
        .filter(|e| e.entity.namespace == Namespace::Value && e.entity.module == module)
        .filter_map(|e| {
            let closures = summaries
                .iter()
                .find(|s| s.name == e.entity.name)?
                .stages
                .len();
            let (arity, ty) = projection.facade(e.scheme.as_ref()?, closures).ok()?;
            Some(Facade {
                name: e.entity.name.clone(),
                arity,
                ty,
            })
        })
        .collect();
    if facades.is_empty() {
        return Vec::new();
    }
    let file = path(module);
    let stem = file
        .rsplit_once('.')
        .map_or(file.as_str(), |(s, _)| s)
        .to_owned();
    let base = file.rsplit('/').next().unwrap_or(&file).to_owned();
    let here = format!("{stem}.promise.js");
    let import = |m: &str| codegen::relative(&here, &path(m));
    let (js, dts) = facade_files(&projection, &format!("./{base}"), &facades, &import);
    vec![
        Artifact {
            path: here,
            contents: js,
        },
        Artifact {
            path: format!("{stem}.promise.d.ts"),
            contents: dts,
        },
    ]
}

/// Declarations and Promise facades share the compiler's projection rules.
/// These host outputs need only plain interfaces and ABI summaries; they
/// do not require a checker call from the backend component.
pub fn shared_files(
    module: &str,
    built: &Interface,
    typing: &Typing<'_>,
    dts: bool,
    promise_facade: bool,
) -> (Vec<Artifact>, Vec<Diagnostic>) {
    let mut out = Vec::new();
    let mut diagnostics = Vec::new();
    if dts
        && let Some((text, refused)) = declarations(
            module,
            typing.interface,
            typing.package,
            typing.path,
            typing.foreign,
            typing.rt,
        )
    {
        out.push(Artifact {
            path: dts_path(&(typing.path)(module)),
            contents: text,
        });
        for (name, reason) in refused {
            diagnostics.push(Diagnostic::new(
                codes::F004,
                Severity::Error,
                format!("`{module}.{name}` has no TypeScript form: {reason}"),
            ));
        }
    }
    #[cfg(not(target_arch = "wasm32"))]
    if promise_facade {
        out.extend(facade(
            module,
            built,
            typing.interface,
            typing.package,
            typing.path,
            typing.foreign,
            typing.rt,
        ));
    }
    #[cfg(target_arch = "wasm32")]
    let _ = (built, promise_facade);
    (out, diagnostics)
}

/// Preserve native source-map path rules as frontend data for a component.
#[cfg(feature = "native-project")]
pub fn source_path(settings: &Settings<'_>, output: &str, file: FileId) -> String {
    relative_source(&map_dir(settings, output), &source(settings, file))
}

/// The directory the source map of `output` is written to: the source paths
/// of every output in it are the same.
#[cfg(feature = "native-project")]
pub fn map_dir(settings: &Settings<'_>, output: &str) -> PathBuf {
    let map_dir = normalize(&settings.out_dir.join(output));
    map_dir
        .parent()
        .map_or_else(|| settings.out_dir.to_path_buf(), Path::to_path_buf)
}

/// The source paths of `files` in the source maps written to each of
/// `map_dirs`.
#[cfg(feature = "native-project")]
pub fn source_paths(
    settings: &Settings<'_>,
    map_dirs: &[PathBuf],
    files: &[FileId],
) -> Vec<Vec<String>> {
    let sources: Vec<_> = files.iter().map(|&file| source(settings, file)).collect();
    let dirs: Vec<usize> = (0..map_dirs.len()).collect();
    parallel(&dirs, |at| {
        let paths = sources.iter();
        paths
            .map(|source| relative_source(&map_dirs[at], source))
            .collect()
    })
}

/// The path of a source file, normalized, or the name of one without a path.
#[cfg(feature = "native-project")]
fn source(settings: &Settings<'_>, file: FileId) -> Result<PathBuf, String> {
    let source = (settings.source_path)(file);
    if Path::new(&source).is_absolute() {
        Ok(normalize(Path::new(&source)))
    } else {
        Err(source)
    }
}

#[cfg(feature = "native-project")]
fn relative_source(map_dir: &Path, source: &Result<PathBuf, String>) -> String {
    match source {
        Ok(path) => specifier(map_dir, path),
        Err(name) => name.clone(),
    }
}
