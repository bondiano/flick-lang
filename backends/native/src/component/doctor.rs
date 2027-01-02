//! Pure read-only `doctor` plan for `flick/native` reporting pinned LLVM 23 tools.

use flick_backend::command::{
    self, Descriptor, Diagnostic, Invocation, Parameter, Plan, Severity, Style, ValueKind,
};

pub(super) fn descriptor() -> Descriptor {
    let param = |name: &str, multiple: bool, help: &str| Parameter {
        name: name.into(),
        kind: ValueKind::Text,
        multiple,
        required: false,
        help: help.into(),
    };
    Descriptor {
        name: "doctor".into(),
        summary: "Checks the LLVM/LLD toolchain for `flick doctor --target native`".into(),
        positionals: Vec::new(),
        options: vec![
            param(
                "in-project",
                false,
                "Whether `flick doctor` is running inside a project",
            ),
            param("compiler", false, "Flick compiler version"),
            param("granted-tools", true, "Tools granted to `flick/native`"),
        ],
        inputs: Vec::new(),
        reads: Vec::new(),
        writes: Vec::new(),
        style: Style::Plan,
    }
}

fn push(lines: &mut Vec<Diagnostic>, ok: Option<bool>, what: &str, detail: &str) {
    let (code, severity) = match ok {
        Some(true) => ("doctor-ok", Severity::Note),
        Some(false) => ("doctor-fail", Severity::Error),
        None => ("doctor-note", Severity::Note),
    };
    lines.push(Diagnostic {
        code: code.into(),
        severity,
        message: format!("{what}\n{detail}"),
        notes: Vec::new(),
        span: None,
        help: None,
    });
}

pub(super) fn run(invocation: &Invocation) -> Result<Plan, Vec<Diagnostic>> {
    if invocation.name != "doctor" {
        return Err(command::unknown(&invocation.name));
    }
    let arg = |name: &str| {
        invocation
            .arguments
            .iter()
            .find(|a| a.name == name)
            .map_or(&[][..], |a| a.values.as_slice())
    };
    let in_project = arg("in-project").first().map(String::as_str) == Some("true");
    let granted = arg("granted-tools");
    let mut lines = Vec::new();
    for tool_id in ["opt", "llc", "clang", "wasm-ld", "llvm-ar"] {
        let found = invocation
            .tools
            .iter()
            .find(|t| t.id == tool_id && !t.sha256.is_empty() && !t.version.is_empty());
        match found {
            Some(tool) => push(&mut lines, Some(true), tool_id, &tool.version),
            None => push(
                &mut lines,
                Some(false),
                tool_id,
                "not found (enter `nix develop .#llvm` for pinned LLVM 23.1.3)",
            ),
        }
    }
    let profdata = invocation
        .tools
        .iter()
        .find(|t| t.id == "llvm-profdata" && !t.sha256.is_empty() && !t.version.is_empty());
    match profdata {
        Some(tool) => push(&mut lines, Some(true), "llvm-profdata", &tool.version),
        None => push(
            &mut lines,
            None,
            "llvm-profdata",
            "not found (optional; needed only to merge native `--pgo-profile` `.profraw` runs)",
        ),
    }
    if in_project && !granted.iter().any(|t| t == "opt") {
        push(
            &mut lines,
            None,
            "tools",
            "`[tools]` does not allow `flick/native` LLVM tools: add `\"flick/native\" = [\"opt\", \"llc\", \"clang\", \"wasm-ld\"]`",
        );
    }

    let mut plan = Plan::empty();
    plan.diagnostics = lines;
    Ok(plan)
}
