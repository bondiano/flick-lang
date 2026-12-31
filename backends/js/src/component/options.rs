//! The options of a build, checked against those the backend declares.

use super::failure;
use crate::codegen::Labels;
use crate::exports;
use flick_backend::{BuildRequest, Diagnostic};
use std::collections::BTreeSet;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum BuildKind {
    App,
    Library,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum LibraryFormat {
    Esm,
    Cjs,
    Iife,
}

#[allow(
    clippy::struct_excessive_bools,
    reason = "one per declared JS backend option"
)]
pub(super) struct ParsedOptions {
    pub rt: bool,
    pub typescript: bool,
    pub declarations: bool,
    pub schema_aot: bool,
    pub inspect: bool,
    pub check: bool,
    pub devtools: Option<String>,
    pub labels: Labels,
    pub kind: BuildKind,
    pub format: LibraryFormat,
    pub global_name: Option<String>,
}

pub(super) fn runtime_options(request: &BuildRequest) -> Result<ParsedOptions, Vec<Diagnostic>> {
    let option = |key| {
        request
            .target
            .options
            .iter()
            .find(|o| o.key == key)
            .map(|o| o.value.as_str())
    };
    let flag = |key| match option(key) {
        None | Some("false") => Ok(false),
        Some("true") => Ok(true),
        Some(other) => Err(failure(format!("invalid boolean `{other}` for {key}"))),
    };
    let rt = match option("option.runtime") {
        Some("rt") | None => true,
        Some("effect") => false,
        Some(other) => return Err(failure(format!("unknown runtime `{other}`"))),
    };
    let typescript = flag("option.typescript")?;
    let declarations = flag("option.declarations")?;
    let _promise_facade = flag("option.promise-facade")?;
    let schema_aot = flag("option.schema-aot")?;
    let devtools = option("option.devtools").map(str::to_owned);
    let (kind, format, global_name) = parse_library_options(request, typescript)?;
    let labels = match option("labels") {
        Some("all") => Labels::All,
        Some("components") => Labels::Components,
        Some("none") => Labels::None,
        _ => return Err(failure("missing or unknown labels")),
    };
    let mut seen = BTreeSet::new();
    for option in &request.target.options {
        if !seen.insert(&option.key)
            || !matches!(
                option.key.as_str(),
                "command"
                    | "host.os"
                    | "labels"
                    | "option.typescript"
                    | "option.declarations"
                    | "option.promise-facade"
                    | "option.schema-aot"
                    | "option.runtime"
                    | "option.devtools"
                    | "option.kind"
                    | "option.format"
                    | "option.global-name"
            )
        {
            return Err(failure(format!(
                "unsupported or duplicate JS option {}",
                option.key
            )));
        }
    }
    let (inspect, check) = match option("command") {
        Some("build" | "run" | "dev" | "test") => (false, false),
        Some("inspect") => (true, false),
        Some("check") => (false, true),
        _ => return Err(failure("missing or unknown command")),
    };
    Ok(ParsedOptions {
        rt,
        typescript,
        declarations,
        schema_aot,
        inspect,
        check,
        devtools,
        labels,
        kind,
        format,
        global_name,
    })
}

fn parse_library_options(
    request: &BuildRequest,
    typescript: bool,
) -> Result<(BuildKind, LibraryFormat, Option<String>), Vec<Diagnostic>> {
    let option = |key: &str| {
        request
            .target
            .options
            .iter()
            .find(|o| o.key == key)
            .map(|o| o.value.as_str())
    };
    let kind = match option("option.kind") {
        None | Some("app") => BuildKind::App,
        Some("library") => BuildKind::Library,
        Some(other) => return Err(failure(format!("unknown JS build kind `{other}`"))),
    };
    let format = match option("option.format") {
        None | Some("esm") => LibraryFormat::Esm,
        Some("cjs") => LibraryFormat::Cjs,
        Some("iife") => LibraryFormat::Iife,
        Some(other) => return Err(failure(format!("unknown JS library format `{other}`"))),
    };
    let global_name = option("option.global-name").map(str::to_owned);
    if kind != BuildKind::Library && format != LibraryFormat::Esm {
        return Err(failure(
            "JS option `format` (`cjs`/`iife`) requires `[target.js] kind = \"library\"`",
        ));
    }
    if let Some(name) = &global_name {
        if format != LibraryFormat::Iife {
            return Err(failure(
                "JS option `global-name` requires `[target.js] format = \"iife\"`",
            ));
        }
        if !exports::is_valid_js_ident(name) {
            return Err(failure(format!(
                "invalid JavaScript identifier `{name}` for option `global-name`"
            )));
        }
    }
    if typescript && format != LibraryFormat::Esm {
        return Err(failure(
            "`typescript = true` is only supported with `format = \"esm\"`",
        ));
    }
    Ok((kind, format, global_name))
}
