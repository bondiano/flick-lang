//! A build for the go target: for each entry a Go module under
//! `go/<entry>/`, the program's code and the runtime, which `flick build`
//! then compiles with `go build` into the executable `flick-<entry>`.

use std::collections::BTreeMap;
use std::env;
use std::path::Path;

use super::{Artifact, Settings, builtin_modules, optimized_with_cost, specifier};
use crate::codegen::Known;
pub use crate::codegen::go::go_mod;
use crate::codegen::go::{
    self, Bindings, GO_SUM, Input, Output, PACKAGES, Package, Unsupported, go_mod_with_deps,
    reachable_runtime, specialize,
};
use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::ir::{self, ItemKind};
use crate::project::{Compilation, normalize};
use crate::source::{SourceFile, SourceMap};
use crate::types;
use crate::world::PerWorld;
use flick_backend_support::opt::eval::ReviewedPrimitives;

/// The name of the Go module and executable that runs a project's tests.
pub const TEST: &str = "test";

/// The file of each Go module that lists what the build wrote in it, one path
/// of the output directory a line: `go build` compiles every file of a
/// package, so the next build into that directory removes the listed files it
/// no longer writes.
pub const FILES: &str = ".flick-files";

/// The directory of the Go module of the entry `name`.
pub fn module_dir(name: &str) -> String {
    format!("go/{name}")
}

/// The executable of the entry `name`, beside the runners of the JS target;
/// `.exe` when Go builds for windows, by `GOOS` or else the host.
pub fn executable(name: &str) -> String {
    let file = format!("flick-{name}");
    let windows = env::var("GOOS").map_or(cfg!(windows), |os| os == "windows");
    if windows { format!("{file}.exe") } else { file }
}

/// The Go modules of the app's entries, or with `suites` the one Go module
/// `test` that runs their tests, and what could not be compiled; `read`
/// gives the text of a Go file beside a foreign JS module, if any.
pub fn emit(
    compilation: &Compilation,
    sources: &SourceMap,
    settings: &Settings,
    suites: &[String],
    test: bool,
    read: &dyn Fn(&Path) -> Option<String>,
) -> (Vec<Artifact>, Vec<Diagnostic>) {
    let (out, diagnostics, _) = emit_with_specialize(
        compilation,
        sources,
        settings,
        (suites, test),
        &specialize::SpecializeConfig::default(),
        read,
    );
    (out, diagnostics)
}

/// Emits Go artifacts using `spec_config` in release builds and returns the
/// per-entry [`specialize::GoSpecializeReport`]s recorded during specialization.
pub fn emit_with_specialize(
    compilation: &Compilation,
    sources: &SourceMap,
    settings: &Settings,
    (suites, test): (&[String], bool),
    spec_config: &specialize::SpecializeConfig,
    read: &dyn Fn(&Path) -> Option<String>,
) -> (
    Vec<Artifact>,
    Vec<Diagnostic>,
    Vec<specialize::GoSpecializeReport>,
) {
    let mut diagnostics = Vec::new();
    let mut reports = Vec::new();
    let tests = [(TEST.to_owned(), String::new())];
    let programs = if !test && suites.is_empty() {
        settings.entries
    } else {
        &tests[..]
    };
    if programs.is_empty() {
        diagnostics.push(Diagnostic::new(
            codes::P012,
            Severity::Error,
            "the go target builds an app: there is no entry whose `main` it runs",
        ));
        return (Vec::new(), diagnostics, reports);
    }
    let modules = &compilation.modules;
    let own: Vec<&str> = modules.iter().map(|m| m.name.as_str()).collect();
    let lang = ir::lang_items_of(&own);
    let known = Known::of_program(&lang, &own);
    let go_bindings = bindings();
    let is_builtin = |owner: &str| !modules.iter().any(|m| m.name == owner);
    let primitives = settings.release.then(|| {
        ReviewedPrimitives::build(
            builtin_modules(),
            &is_builtin,
            &known,
            &|module, foreign, prim| go_bindings.allows_primitive(module, foreign, prim),
        )
    });
    let builtins: Vec<&ir::Module> = builtin_modules()
        .iter()
        .filter(|m| is_builtin(&m.name))
        .collect();
    let raw_own: Vec<&ir::Module> = modules.iter().map(|m| &*m.ir).collect();
    let inline_cost = settings
        .release
        .then(|| go::GoInlineCost::new(&known, &raw_own, &builtins, go_bindings));
    let optimized: Vec<ir::Module> = modules
        .iter()
        .map(|module| {
            if let (Some(prims), Some(cost)) = (primitives.as_ref(), inline_cost.as_ref()) {
                optimized_with_cost(modules, module, false, prims, cost).0
            } else {
                (*module.ir).clone()
            }
        })
        .collect();
    let own: Vec<&ir::Module> = optimized.iter().collect();
    let foreign = foreign_files(compilation, settings, read);
    let lines: Vec<&[u32]> = sources.files().map(SourceFile::line_starts).collect();
    let source_texts: Vec<&str> = sources.files().map(|f| f.text.as_str()).collect();
    let mut out = Vec::new();
    for (name, entry) in programs {
        let dir = module_dir(name);
        let module_path = settings.out_dir.join(&dir);
        let paths: BTreeMap<String, String> = (modules.iter())
            .map(|c| (c.name.clone(), specifier(&module_path, &normalize(&c.path))))
            .collect();
        let Some(output) = compile_go_entry(
            (&own, &builtins, &lang, &known),
            (entry, suites, test, settings.release),
            &EntrySources {
                paths: &paths,
                lines: &lines,
                source_texts: &source_texts,
                foreign: &foreign,
            },
            spec_config,
            (&mut diagnostics, &mut reports),
        ) else {
            continue;
        };
        push_entry_artifacts(compilation, &dir, output, &mut out);
    }
    (out, diagnostics, reports)
}

struct EntrySources<'a> {
    paths: &'a BTreeMap<String, String>,
    lines: &'a [&'a [u32]],
    source_texts: &'a [&'a str],
    foreign: &'a BTreeMap<(String, String), (String, String)>,
}

fn compile_go_entry(
    (own, builtins, lang, known): (&[&ir::Module], &[&ir::Module], &[ir::LangItem], &Known<'_>),
    (entry, suites, test, release): (&str, &[String], bool, bool),
    src: &EntrySources<'_>,
    spec_config: &specialize::SpecializeConfig,
    (diagnostics, reports): (
        &mut Vec<Diagnostic>,
        &mut Vec<specialize::GoSpecializeReport>,
    ),
) -> Option<Output> {
    if !release {
        let output = go::go(&Input {
            own,
            builtins,
            entry,
            suites,
            test,
            paths: src.paths,
            lines: src.lines,
            sources: src.source_texts,
            foreign: src.foreign,
            bindings: bindings(),
            lang: known,
        });
        diagnostics.extend(output.diagnostics.iter().cloned().map(unsupported));
        return Some(output);
    }
    let roots = specialize::entry_roots(entry, suites, test);
    let spec = match specialize::specialize_program(own, builtins, lang, &roots, spec_config) {
        Ok(s) => s,
        Err(u) => {
            diagnostics.push(unsupported(u));
            return None;
        }
    };
    let spec_own: Vec<&ir::Module>;
    let spec_builtins: Vec<&ir::Module>;
    let (emit_own, emit_builtins) = match &spec {
        Some(s) => {
            spec_own = s.own.iter().collect();
            spec_builtins = s.builtins.iter().collect();
            (&spec_own[..], &spec_builtins[..])
        }
        None => (own, builtins),
    };
    let output = go::go_release(&Input {
        own: emit_own,
        builtins: emit_builtins,
        entry,
        suites,
        test,
        paths: src.paths,
        lines: src.lines,
        sources: src.source_texts,
        foreign: src.foreign,
        bindings: bindings(),
        lang: known,
    });
    diagnostics.extend(output.diagnostics.iter().cloned().map(unsupported));
    if let Some(s) = spec {
        match specialize::finish_report(&output, s.stats, spec_config, own, &roots) {
            Ok(report) => reports.push(report),
            Err(u) => diagnostics.push(unsupported(u)),
        }
    }
    Some(output)
}

fn push_entry_artifacts(
    compilation: &Compilation,
    dir: &str,
    output: Output,
    out: &mut Vec<Artifact>,
) {
    let go_deps: BTreeMap<String, String> = compilation
        .target_dependencies
        .iter()
        .filter(|d| d.target == "go")
        .map(|d| (d.name.clone(), d.version.clone()))
        .collect();
    append_program_artifacts(dir, output.files, &output.packages, &go_deps, out);
}

fn append_program_artifacts(
    dir: &str,
    code: Vec<(String, String)>,
    reached_packages: &[&str],
    go_deps: &BTreeMap<String, String>,
    out: &mut Vec<Artifact>,
) {
    let packages: Vec<&Package> = PACKAGES
        .iter()
        .filter(|p| reached_packages.contains(&p.name))
        .collect();
    out.push(Artifact {
        path: format!("{dir}/go.mod"),
        contents: go_mod_with_deps(&packages, go_deps),
    });
    // the modules of a package go build downloads once; go.sum pins them
    if !packages.is_empty() {
        out.push(Artifact {
            path: format!("{dir}/go.sum"),
            contents: GO_SUM.to_owned(),
        });
    }
    out.extend(
        packages
            .iter()
            .flat_map(|p| p.files)
            .map(|(path, contents)| Artifact {
                path: format!("{dir}/{path}"),
                contents: (*contents).to_owned(),
            }),
    );
    let runtime = reachable_runtime(&code, &packages);
    out.extend(code.into_iter().map(|(path, contents)| Artifact {
        path: format!("{dir}/{path}"),
        contents,
    }));
    out.extend(runtime.into_iter().map(|(path, contents)| Artifact {
        path: format!("{dir}/flickrt/{path}"),
        contents: contents.to_owned(),
    }));
    out.push(listing(dir, out));
}

/// The path the `//line` directives of a Go module of the build give the
/// source of `module`: relative to the project's root, or else to the nearest
/// directory that has the output too. It never climbs: Go makes a path that
/// leaves its package absolute, which `-trimpath` keeps, and its build cache
/// then gives the paths of one copy of a project to another.
pub fn line_path(settings: &Settings, module: &Path) -> String {
    let base = settings.root.unwrap_or(settings.out_dir);
    let path = specifier(base, &normalize(module));
    path.trim_start_matches("../")
        .trim_start_matches("./")
        .to_owned()
}

/// The Go file beside each foreign JS module a module of `compilation` names
/// relative to it: by the module and the specifier, its name in the Go module
/// and its text, which `read` gives.
pub fn foreign_files(
    compilation: &Compilation,
    settings: &Settings,
    read: &dyn Fn(&Path) -> Option<String>,
) -> BTreeMap<(String, String), (String, String)> {
    // `./x.mjs` of a module is `x.go` beside it, named in the Go module by its
    // path; a library's by its package and its path in it, as no store path ships
    let foreign_file = |module: &str, spec: &str| {
        let path = normalize(&(settings.source_dir)(module)?.join(spec)).with_extension("go");
        let text = read(&path)?;
        let named = (compilation.library_of(module)).and_then(|(name, dir)| {
            Some(Path::new("/").join(name).join(path.strip_prefix(dir).ok()?))
        });
        let name: String = (named.as_ref().unwrap_or(&path))
            .with_extension("")
            .to_string_lossy()
            .chars()
            .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
            .collect();
        Some((format!("ffi{name}.go"), text))
    };
    let mut foreign = BTreeMap::new();
    for c in &compilation.modules {
        for item in &c.ir.items {
            if let ItemKind::Foreign(f) = &item.kind
                && let Some(spec) = f.binding.from().filter(|s| go::is_relative(s))
            {
                let key = (c.name.clone(), spec.to_owned());
                if !foreign.contains_key(&key)
                    && let Some(file) = foreign_file(&c.name, spec)
                {
                    foreign.insert(key, file);
                }
            }
        }
    }
    foreign
}

/// What the go target cannot compile yet, as a diagnostic.
pub(crate) fn unsupported(u: Unsupported) -> Diagnostic {
    let d = Diagnostic::new(codes::P012, Severity::Error, u.message);
    match u.span {
        Some(span) => d.with_span(span),
        None => d,
    }
}

/// The Go functions of the runtime the tables of the implicit packages bind
/// JS exports to, read once.
pub fn bindings() -> &'static Bindings {
    static BINDINGS: PerWorld<Bindings> = PerWorld::new();
    BINDINGS.get_or_init(|| Bindings::parse(types::implicit_go_bindings().map(|(.., text)| text)))
}

/// The [`FILES`] of the Go module `dir`: the paths of `out` in it.
fn listing(dir: &str, out: &[Artifact]) -> Artifact {
    let prefix = format!("{dir}/");
    let mut contents = String::new();
    for artifact in out.iter().filter(|a| a.path.starts_with(&prefix)) {
        contents.push_str(&artifact.path);
        contents.push('\n');
    }
    Artifact {
        path: format!("{prefix}{FILES}"),
        contents,
    }
}
