//! Structural native build and link inputs (`[target.native]` `stubs`,
//! `include`, `link`, `pkg-config`, and root-only `cflags`/`ldflags`, #671).

use std::path::Path;

use flick_backend::{
    ArtifactKind, BuildRequest, Diagnostic, InputKind, InputRef, OptionValue, Severity, StepOutput,
    Toolchain, ToolchainStep,
};

use super::policy::{BuildPolicy, DebugInfoPolicy, LtoPolicy};

/// Validated structural native build & link inputs extracted from `BuildRequest`.
pub(super) struct NativeLinkInputs {
    pub(super) stub_sources: Vec<String>,
    pub(super) include_sources: Vec<String>,
    pub(super) include_dirs: Vec<String>,
    pub(super) link_libs: Vec<String>,
    pub(super) cflags: Vec<String>,
    pub(super) ldflags: Vec<String>,
}

fn err(message: impl Into<String>) -> Vec<Diagnostic> {
    vec![Diagnostic {
        code: "P012".into(),
        severity: Severity::Error,
        message: message.into(),
        span: None,
        notes: Vec::new(),
    }]
}

fn option_values<'a>(request: &'a BuildRequest, key: &str) -> Vec<&'a str> {
    let prefixed = format!("option.{key}");
    request
        .target
        .options
        .iter()
        .filter(|o| o.key == key || o.key == prefixed)
        .map(|o| o.value.as_str())
        .collect()
}

fn is_safe_structural_name(name: &str) -> bool {
    let mut chars = name.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !(first.is_ascii_alphanumeric() || first == '_') {
        return false;
    }
    !name.contains("..")
        && chars.all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '.' | '+'))
}

fn normalize_include_dir(raw: &str) -> Option<String> {
    let mut parts = Vec::new();
    for seg in raw.split('/') {
        match seg {
            "" | "." => {}
            ".." => return None,
            other => parts.push(other),
        }
    }
    (!parts.is_empty()).then(|| parts.join("/"))
}

fn validate_raw_flag(kind: &str, flag: &str) -> Result<(), Vec<Diagnostic>> {
    if flag.is_empty() || flag.bytes().any(|b| b == 0 || b == b'\n' || b == b'\r') {
        return Err(err(format!(
            "`[target.native] {kind}` contains an empty or control-character flag"
        )));
    }
    Ok(())
}

/// Validates and extracts structural native inputs from `request`.
pub(super) fn resolve(request: &BuildRequest) -> Result<NativeLinkInputs, Vec<Diagnostic>> {
    let mut link_libs = Vec::new();
    for lib in option_values(request, "link") {
        if !is_safe_structural_name(lib) {
            return Err(err(format!(
                "invalid `[target.native] link` library name `{lib}`; expected a structural name without leading `-` or path separators"
            )));
        }
        link_libs.push(lib.to_owned());
    }
    for pkg in option_values(request, "pkg-config") {
        if !is_safe_structural_name(pkg) {
            return Err(err(format!(
                "invalid `[target.native] pkg-config` module name `{pkg}`; expected a structural package identifier"
            )));
        }
    }
    let mut cflags = Vec::new();
    for flag in option_values(request, "cflags") {
        validate_raw_flag("cflags", flag)?;
        cflags.push(flag.to_owned());
    }
    let mut ldflags = Vec::new();
    for flag in option_values(request, "ldflags") {
        validate_raw_flag("ldflags", flag)?;
        ldflags.push(flag.to_owned());
    }
    let mut include_dirs = Vec::new();
    for dir in option_values(request, "include") {
        let Some(norm) = normalize_include_dir(dir) else {
            return Err(err(format!(
                "invalid `[target.native] include` path `{dir}`; expected a project-relative directory"
            )));
        };
        include_dirs.push(norm);
    }

    let mut stub_sources = Vec::new();
    let mut include_sources = Vec::new();
    for input in &request.inputs {
        if input.kind != InputKind::Resource {
            continue;
        }
        if input.id.starts_with("resource/stubs/") {
            if Path::new(&input.id)
                .extension()
                .is_some_and(|ext| ext.eq_ignore_ascii_case("c"))
            {
                stub_sources.push(input.id.clone());
            } else {
                include_sources.push(input.id.clone());
            }
        } else if input.id.starts_with("resource/include/") {
            include_sources.push(input.id.clone());
        }
    }
    stub_sources.sort();
    include_sources.sort();

    Ok(NativeLinkInputs {
        stub_sources,
        include_sources,
        include_dirs,
        link_libs,
        cflags,
        ldflags,
    })
}

/// Appends isolated, content-addressed `ToolchainStep`s compiling each declared
/// C99 stub (`[target.native] stubs`), returning their object link inputs.
pub(super) fn append_stub_steps(
    inputs: &NativeLinkInputs,
    clang_tool: &Toolchain,
    policy: &BuildPolicy,
    steps: &mut Vec<ToolchainStep>,
    link_deps: &mut Vec<String>,
    link_inputs: &mut Vec<InputRef>,
    link_objs: &mut Vec<String>,
) {
    for (idx, stub_id) in inputs.stub_sources.iter().enumerate() {
        let step_id = format!("native-stub-cc-{idx}");
        let obj_id = format!("native-stub-obj-{idx}");
        let obj_path = format!("stub_{idx}.o");
        let mut cc_args = vec![
            policy.llvm_opt.clang_flag().into(),
            "-std=c99".into(),
            "-fPIC".into(),
            "-Wno-unused-command-line-argument".into(),
        ];
        match policy.debug_info {
            DebugInfoPolicy::Full => cc_args.push("-g".into()),
            DebugInfoPolicy::LineTables => cc_args.push("-gline-tables-only".into()),
            DebugInfoPolicy::None => {}
        }
        match policy.lto {
            LtoPolicy::None => {}
            LtoPolicy::Thin => cc_args.push("-flto=thin".into()),
            LtoPolicy::Full => cc_args.push("-flto=full".into()),
        }
        for dir in &inputs.include_dirs {
            cc_args.push(format!("-I.flick-inputs/resource/include/{dir}"));
        }
        cc_args.extend(inputs.cflags.iter().cloned());
        cc_args.extend([
            "-c".into(),
            format!(".flick-inputs/{stub_id}"),
            "-o".into(),
            obj_path.clone(),
        ]);

        let mut cc_inputs = Vec::with_capacity(1 + inputs.include_sources.len());
        cc_inputs.push(InputRef::Source(stub_id.clone()));
        for hdr in &inputs.include_sources {
            cc_inputs.push(InputRef::Source(hdr.clone()));
        }

        steps.push(ToolchainStep {
            id: step_id.clone(),
            dependencies: Vec::new(),
            toolchain: clang_tool.clone(),
            arguments: cc_args,
            environment: vec![OptionValue {
                key: "NIX_HARDENING_ENABLE".into(),
                value: String::new(),
            }],
            inputs: cc_inputs,
            outputs: vec![StepOutput {
                id: obj_id.clone(),
                path: obj_path.clone(),
                kind: ArtifactKind::Object,
            }],
        });
        link_deps.push(step_id);
        link_inputs.push(InputRef::Artifact(obj_id));
        link_objs.push(obj_path);
    }
}
