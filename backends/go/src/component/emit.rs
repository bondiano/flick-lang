//! A Go module per program, with the runtime beside it, and the host step
//! that builds its executable.

use flick_backend_support::reach::Key;
use flick_backend_support::specialize::templates::ARTIFACT_PREFIX;
use std::collections::{BTreeMap, BTreeSet};

use flick_backend::{
    Artifact, ArtifactKind, BuildRequest, BuildResult, Diagnostic, InputRef, Launch, LaunchKind,
    OptionValue, Profile, Severity, Span, StepOutput, Toolchain, ToolchainStep,
};

use super::data::{BuildKind, Command, Data};
use super::emit_entry::{
    emit_library_sources, emit_program_entry, inspect_module_output, prepare_modules_in_place,
};
use super::failure;
use crate::codegen::packages;
use crate::codegen::{
    GO_SUM, Output, PACKAGES, Package, RuntimeUse, Unsupported, go_mod_with_deps, merge_go_sum,
};
use crate::specialize::entry_roots;

/// The name of the program that runs a project's tests.
const TEST: &str = "test";
/// The Go module directory name for source-only builds without a `main` entry.
const LIB: &str = "lib";

/// What the programs of a build start with, or `None` when it emits all of its
/// modules or asks for one of them.
fn roots(request: &BuildRequest, data: &Data) -> Option<Vec<Key>> {
    if data.command == Command::Test {
        let suites: Vec<_> = (request.test_roots.iter().map(|s| s.module.clone())).collect();
        return Some(entry_roots("", &suites, true));
    }
    if data.command == Command::Inspect || request.entries.is_empty() {
        return None;
    }
    let entries = request.entries.iter();
    Some(
        entries
            .flat_map(|e| entry_roots(&e.symbol.module, &[], false))
            .collect(),
    )
}

pub(super) fn generate(
    request: &BuildRequest,
    mut data: Data,
) -> Result<BuildResult, Vec<Diagnostic>> {
    let roots = roots(request, &data);
    let (is_own, inline_stats) = prepare_modules_in_place(request, &mut data, roots.as_deref());
    // a built-in module has no source of the build to name
    let paths: BTreeMap<String, String> = (data.program.modules.iter())
        .zip(&is_own)
        .filter(|&(_, &own)| own)
        .filter_map(|(m, _)| Some((m.name.clone(), data.facts.get(&m.name)?.line_path.clone())))
        .collect();
    if data.command == Command::Inspect {
        return inspect_module_output(request, &mut data, &is_own, &paths);
    }
    if data.kind == BuildKind::Library {
        return Err(failure(
            "P012",
            "Go library artifacts (`[target.go] kind = \"library\"`) are not implemented yet",
        ));
    }
    let emit_sources_only = data.command == Command::Build && data.sources_only;
    let programs: Vec<(&str, &str)> = if data.command == Command::Test {
        vec![(TEST, "")]
    } else {
        (request.entries.iter())
            .map(|e| (e.name.as_str(), e.symbol.module.as_str()))
            .collect()
    };
    let library_sources = emit_sources_only && programs.is_empty();
    if programs.is_empty() && !library_sources {
        return Err(failure(
            "P012",
            "the go target builds an app: there is no entry whose `main` it runs; pass `--sources-only` (or set `[target.go] sources-only = true`) to emit Go sources without building a binary",
        ));
    }
    let go = if emit_sources_only {
        None
    } else {
        let Some(go) = request.toolchains.iter().find(|t| t.id == "go") else {
            return Err(failure(
                "P029",
                "the go target needs the host tool `go`: install Go 1.23 or later and allow it, with `[tools]` `\"flick/go\" = [\"go\"]` in a project or `--allow-tool go` outside one",
            ));
        };
        Some(go)
    };
    let suites: Vec<String> = if data.command == Command::Test {
        (request.test_roots.iter())
            .map(|s| s.module.clone())
            .collect()
    } else {
        vec![]
    };
    let mut result = BuildResult {
        artifacts: vec![],
        steps: vec![],
        runtime_dependencies: vec![],
        launches: vec![],
        diagnostics: vec![],
    };
    let mut unsupported = Vec::new();
    if library_sources {
        if let Some(output) = emit_library_sources(
            request,
            &mut data,
            (&is_own, &inline_stats),
            &paths,
            &mut unsupported,
        ) {
            add(&mut result, &data, None, LIB, output.into());
        }
    } else {
        let single_release = programs.len() == 1 && request.target.profile == Profile::Release;
        // emitting the only program in release takes the modules
        let modules: Vec<(String, bool)> = (data.program.modules.iter())
            .map(|module| (module.name.clone(), packages::go_code(module)))
            .collect();
        for (name, entry) in programs {
            let Some(mut output) = emit_program_entry(
                request,
                &mut data,
                (&is_own, &inline_stats, single_release),
                &paths,
                (entry, &suites),
                &mut unsupported,
            ) else {
                continue;
            };
            // as a build in units writes them
            if go.is_some()
                && let Some(files) = packages::split(&output.files, &modules)
            {
                output.files = files;
            }
            add(&mut result, &data, go, name, output.into());
        }
    }
    finish_build(result, &data, unsupported)
}

fn finish_build(
    mut result: BuildResult,
    data: &Data,
    unsupported: Vec<Unsupported>,
) -> Result<BuildResult, Vec<Diagnostic>> {
    if unsupported.is_empty() {
        for page in data.templates.pages() {
            let mut bytes = vec![];
            ciborium::into_writer(&(ciborium::Value::Bytes(page.bytes), page.uses), &mut bytes)
                .expect("template result serializes");
            result.artifacts.push(Artifact {
                id: format!("{ARTIFACT_PREFIX}{}", page.module),
                path: format!(".flick-templates/{}.cbor", page.module),
                kind: ArtifactKind::Metadata,
                bytes,
            });
        }
        Ok(result)
    } else {
        Err(unsupported.into_iter().map(diagnostic).collect())
    }
}

/// The Go files of a program and what they need.
pub(super) struct Code {
    /// By path in the Go module, without the text of a file that is written
    /// apart.
    pub files: Vec<(String, Option<String>)>,
    /// The optional packages of the runtime it reaches.
    pub packages: Vec<String>,
    pub go_imports: BTreeSet<String>,
    pub runtime: RuntimeUse,
}

impl From<Output> for Code {
    fn from(output: Output) -> Self {
        Self {
            runtime: RuntimeUse::of_code(&output.files),
            files: (output.files.into_iter())
                .map(|(path, text)| (path, Some(text)))
                .collect(),
            packages: output.packages.into_iter().map(str::to_owned).collect(),
            go_imports: output.go_imports,
        }
    }
}

/// The source `path` of the Go module `go/<name>`.
pub(super) fn source(name: &str, path: &str, text: String) -> Artifact {
    Artifact {
        id: format!("go:go/{name}/{path}"),
        path: format!("go/{name}/{path}"),
        kind: ArtifactKind::Source,
        bytes: text.into_bytes(),
    }
}

/// The Go module `go/<name>` of a program, and (when `go` is `Some`) the step
/// that builds it and the launch of its executable.
pub(super) fn add(
    result: &mut BuildResult,
    data: &Data,
    go: Option<&Toolchain>,
    name: &str,
    code: Code,
) {
    let dir = format!("go/{name}");
    let packages: Vec<&Package> = (PACKAGES.iter())
        .filter(|p| code.packages.iter().any(|name| name == p.name))
        .collect();
    let uses_go_deps = data.go_deps.keys().any(|dep| {
        let prefix = format!("{dep}/");
        code.go_imports
            .iter()
            .any(|imp| imp == dep || imp.starts_with(&prefix))
    });
    let mut files = vec![(
        "go.mod".to_owned(),
        Some(go_mod_with_deps(&packages, &data.go_deps)),
    )];
    let seed_sum = merge_go_sum(
        (!packages.is_empty()).then_some(GO_SUM),
        data.project_go_sum.as_deref(),
    );
    let capture_generated_go_sum = if let Some(sum) = seed_sum {
        files.push(("go.sum".to_owned(), Some(sum)));
        false
    } else {
        // `go build -mod=mod` generates `go.sum` when imported `[target.go.dependencies]`
        // are present and no runtime or project `go.sum` was seeded.
        uses_go_deps
    };
    let runtime = code.runtime.files(&packages);
    let package_files = packages.iter().flat_map(|p| p.files);
    files.extend(package_files.map(|(p, c)| ((*p).to_owned(), Some((*c).to_owned()))));
    files.extend(code.files);
    files.extend(
        runtime
            .into_iter()
            .map(|(p, c)| (format!("flickrt/{p}"), Some(c.to_owned()))),
    );
    let inputs = go.map(|_| {
        files
            .iter()
            .map(|(path, _)| InputRef::Artifact(format!("go:{dir}/{path}")))
            .collect()
    });
    result
        .artifacts
        .extend((files.into_iter()).filter_map(|(path, text)| Some(source(name, &path, text?))));
    if let (Some(go), Some(inputs)) = (go, inputs) {
        push_build_and_launch(
            result,
            data,
            go,
            name,
            &dir,
            inputs,
            capture_generated_go_sum,
        );
    }
}

fn push_build_and_launch(
    result: &mut BuildResult,
    data: &Data,
    go: &Toolchain,
    name: &str,
    dir: &str,
    inputs: Vec<InputRef>,
    capture_generated_go_sum: bool,
) {
    let executable = format!("flick-{name}{}", if data.windows { ".exe" } else { "" });
    let env = |key: &str, value: &str| OptionValue {
        key: key.into(),
        value: value.into(),
    };
    let mut outputs = vec![StepOutput {
        id: format!("exe:{name}"),
        path: executable,
        kind: ArtifactKind::Executable,
    }];
    if capture_generated_go_sum {
        outputs.push(StepOutput {
            id: format!("gosum:{name}"),
            path: format!("{dir}/go.sum"),
            kind: ArtifactKind::Source,
        });
    }
    // -trimpath keeps the build directory out of Go's cache keys and the binary
    result.steps.push(ToolchainStep {
        id: format!("build:{name}"),
        dependencies: vec![],
        toolchain: go.clone(),
        arguments: ["build", "-C", dir, "-trimpath", "-buildvcs=false", "-o"]
            .into_iter()
            .map(str::to_owned)
            .chain([format!("../../{}", outputs[0].path), ".".to_owned()])
            .collect(),
        // only optional packages and declared Go modules download once
        environment: vec![
            env("GOFLAGS", "-mod=mod"),
            env("GOTOOLCHAIN", "local"),
            env("CGO_ENABLED", if data.cgo { "1" } else { "0" }),
        ],
        inputs,
        outputs,
    });
    result.launches.push(Launch {
        name: name.to_owned(),
        kind: if data.command == Command::Test {
            LaunchKind::Test
        } else {
            LaunchKind::Run
        },
        artifact: format!("exe:{name}"),
        runtime: None,
        runtime_arguments: vec![],
        arguments: vec![],
        environment: vec![],
    });
}

pub(super) fn diagnostic(unsupported: Unsupported) -> Diagnostic {
    Diagnostic {
        code: "P012".into(),
        severity: Severity::Error,
        message: unsupported.message,
        span: unsupported.span.map(|s| Span {
            file: s.file.index(),
            start: s.start,
            end: s.end,
        }),
        notes: vec![],
    }
}

#[cfg(test)]
mod tests {
    use std::{iter, str};

    use super::*;
    use crate::codegen::Bindings;
    use flick_backend_support::specialize::templates::Templates;
    use flick_ir::Program;

    fn test_data(go_deps: &[(&str, &str)], project_go_sum: Option<&str>) -> Data {
        Data {
            templates: Templates::new(&[]),
            program: Program::new("test", vec![], vec![], &|_| String::new()),
            facts: BTreeMap::new(),
            lines: vec![],
            sources: vec![],
            foreign: BTreeMap::new(),
            bindings: Bindings::parse(iter::empty()),
            command: Command::Build,
            windows: false,
            cgo: false,
            kind: BuildKind::App,
            sources_only: false,
            inspect_module: None,
            go_deps: go_deps
                .iter()
                .map(|&(k, v)| (k.to_owned(), v.to_owned()))
                .collect(),
            project_go_sum: project_go_sum.map(str::to_owned),
        }
    }

    fn test_go_tool() -> Toolchain {
        Toolchain {
            id: "go".into(),
            version: "1.23.0".into(),
            sha256: "0".repeat(64),
        }
    }

    fn run_add(
        data: &Data,
        code: Vec<(String, String)>,
        reached: &[&str],
        go_imports: &[&str],
    ) -> BuildResult {
        let mut result = BuildResult {
            artifacts: vec![],
            steps: vec![],
            runtime_dependencies: vec![],
            launches: vec![],
            diagnostics: vec![],
        };
        let imports: BTreeSet<String> = go_imports.iter().map(|&s| s.to_owned()).collect();
        let code = code_of(code, reached, imports);
        add(&mut result, data, Some(&test_go_tool()), "main", code);
        result
    }

    fn code_of(files: Vec<(String, String)>, packages: &[&str], imports: BTreeSet<String>) -> Code {
        Code {
            runtime: RuntimeUse::of_code(&files),
            files: files.into_iter().map(|(p, c)| (p, Some(c))).collect(),
            packages: packages.iter().map(|&p| p.to_owned()).collect(),
            go_imports: imports,
        }
    }

    #[test]
    fn unimported_dep_string_literal_does_not_declare_go_sum_step_output() {
        let data = test_data(&[("example.com/pkg", "v1.0.0")], None);
        let code = vec![(
            "m_App.go".to_owned(),
            "package main\nvar s = \"example.com/pkg\"\n".to_owned(),
        )];
        let res = run_add(&data, code, &[], &[]);
        assert!(
            !res.steps[0]
                .outputs
                .iter()
                .any(|o| o.path.ends_with("go.sum")),
            "unimported string literal must not declare go.sum StepOutput: {:?}",
            res.steps[0].outputs
        );
    }

    #[test]
    fn imported_dep_without_runtime_packages_declares_go_sum_step_output() {
        let data = test_data(&[("example.com/pkg", "v1.0.0")], None);
        let res = run_add(&data, vec![], &[], &["example.com/pkg"]);
        assert!(
            res.steps[0]
                .outputs
                .iter()
                .any(|o| o.path == "go/main/go.sum"),
            "expected go/main/go.sum StepOutput: {:?}",
            res.steps[0].outputs
        );
        assert!(
            !res.artifacts.iter().any(|a| a.path == "go/main/go.sum"),
            "go/main/go.sum must not collide with artifacts"
        );
    }

    #[test]
    fn optional_runtime_package_with_go_deps_preserves_pinned_runtime_go_sum() {
        let pkg_name = PACKAGES.first().expect("optional runtime package").name;
        let data = test_data(&[("example.com/pkg", "v1.0.0")], None);
        let res = run_add(&data, vec![], &[pkg_name], &["example.com/pkg"]);
        let sum_artifact = res
            .artifacts
            .iter()
            .find(|a| a.path == "go/main/go.sum")
            .expect("pinned runtime GO_SUM artifact must be preserved");
        let text = str::from_utf8(&sum_artifact.bytes).expect("utf-8 go.sum");
        assert!(
            text.contains("h1:"),
            "expected pinned runtime checksums in go.sum: {text}"
        );
        assert!(
            !res.steps[0]
                .outputs
                .iter()
                .any(|o| o.path == "go/main/go.sum"),
            "go/main/go.sum must not be duplicated in StepOutput"
        );
    }

    #[test]
    fn sources_only_add_emits_go_module_without_steps_or_launches() {
        let data = test_data(&[], None);
        let code = vec![
            (
                "init.go".to_owned(),
                "package main\n\nfunc flickInit() {}\n".to_owned(),
            ),
            (
                "m_Lib_Math.go".to_owned(),
                "package main\n\nimport \"flick.app/flickrt\"\n\nfunc F_Lib_Math__inc(_ *flickrt.Fiber, x int32) int32 { return x + 1 }\n".to_owned(),
            ),
        ];
        let mut res = BuildResult {
            artifacts: vec![],
            steps: vec![],
            runtime_dependencies: vec![],
            launches: vec![],
            diagnostics: vec![],
        };
        let code = code_of(code, &[], BTreeSet::new());
        add(&mut res, &data, None, LIB, code);
        assert!(res.steps.is_empty(), "expected no steps: {:?}", res.steps);
        assert!(
            res.launches.is_empty(),
            "expected no launches: {:?}",
            res.launches
        );
        assert!(res.artifacts.iter().any(|a| a.path == "go/lib/go.mod"));
        assert!(res.artifacts.iter().any(|a| a.path == "go/lib/init.go"));
        assert!(
            res.artifacts
                .iter()
                .any(|a| a.path == "go/lib/m_Lib_Math.go")
        );
        assert!(
            res.artifacts
                .iter()
                .any(|a| a.path.starts_with("go/lib/flickrt/"))
        );
        assert!(res.artifacts.iter().all(|a| a.kind == ArtifactKind::Source));
    }
}
