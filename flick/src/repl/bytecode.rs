//! Non-executing compilation and terminal entry points for bytecode inspection.

use std::io;
use std::sync::atomic::AtomicBool;

use flick_core::ir::memory::Name;
use flick_core::project::TargetOverride;
use flick_core::repl::{Session, render_diagnostics};
use flick_vm::engine::{self, DisasmScope, DisasmView, Prepared};

use super::bytecode_ui::{self, Exit};
use super::engine::ReplEngine;
use super::terminal::Screen;
use super::view::{CodeViewOptions, ViewProfile, ViewScope};
use crate::vm::lower;

/// A checked phrase and its complete Engine bytecode report.
#[derive(Debug)]
pub struct BytecodeView {
    pub phrase: String,
    pub signature: Option<String>,
    pub options: CodeViewOptions,
    pub release: bool,
    pub is_task: bool,
    pub report: DisasmView,
}

impl BytecodeView {
    /// Compiles a phrase against the current session without evaluating it.
    pub(super) fn compile(
        session: &mut Session,
        phrase: &str,
        options: CodeViewOptions,
        color: bool,
    ) -> Result<Self, String> {
        let release = options.profile.resolve_release(false);
        let code = prepare(session, phrase, release, color)?;
        let report = code.prepared.inspect(&code.module);
        Ok(Self {
            phrase: phrase.to_owned(),
            signature: code.signature,
            options,
            release,
            is_task: code.is_task,
            report,
        })
    }

    fn edit_input(&self, scope: ViewScope) -> String {
        let scope = match scope {
            ViewScope::PhraseOnly => "",
            ViewScope::All => " --all",
        };
        let profile = match self.options.profile {
            ViewProfile::Session => "",
            ViewProfile::Debug => " --debug",
            ViewProfile::Release => " --release",
        };
        let separator = if self.phrase.starts_with("--") {
            " --"
        } else {
            ""
        };
        format!(":bc{scope}{profile}{separator} {}", self.phrase)
    }

    pub(super) fn raw_text(&self, scope: ViewScope) -> &str {
        match scope {
            ViewScope::PhraseOnly => &self.report.text_phrase,
            ViewScope::All => &self.report.text_all,
        }
    }
}

pub(super) fn browse_on_screen(
    screen: &mut Screen,
    engine: &mut dyn ReplEngine,
    view: &mut BytecodeView,
    color: bool,
    interrupt: &AtomicBool,
) -> io::Result<Option<String>> {
    let exit = bytecode_ui::run_on_screen(screen, view, color, interrupt, |phrase, options| {
        engine.inspect_bytecode(phrase, options)
    })?;
    Ok(match exit {
        Exit::Closed => None,
        Exit::Edit(scope) => Some(view.edit_input(scope)),
    })
}

pub(super) fn raw(
    session: &mut Session,
    phrase: &str,
    scope: ViewScope,
    release: bool,
    color: bool,
) -> Result<String, String> {
    let code = prepare(session, phrase, release, color)?;
    let scope = match scope {
        ViewScope::PhraseOnly => DisasmScope::PhraseOnly,
        ViewScope::All => DisasmScope::All,
    };
    Ok(code.prepared.disassemble(&code.module, scope))
}

struct PreparedPhrase {
    prepared: Prepared,
    module: String,
    signature: Option<String>,
    is_task: bool,
}

fn prepare(
    session: &mut Session,
    phrase: &str,
    release: bool,
    color: bool,
) -> Result<PreparedPhrase, String> {
    let vm_override = TargetOverride {
        target: Some("vm".to_owned()),
        target_overridden: true,
        rt: Some(false),
        skip_backend_check_target: true,
        ..TargetOverride::default()
    };
    let checked = session
        .check_view(phrase, Some(&vm_override))
        .map_err(|ds| render_diagnostics(session.sources(), &ds, color))?;
    let entries: Vec<Name> = checked
        .entry_names
        .iter()
        .map(|name| Name::new(&checked.module, name))
        .collect();
    let entry = entries
        .last()
        .ok_or("phrase defines no value binding to disassemble")?;
    let lowered =
        lower::lower(&checked.compilation, &entries, release).map_err(|err| err.to_string())?;
    let prepared = if let Some(root) = &lowered.root {
        engine::prepare_rooted(&lowered.program, entry, root)
    } else {
        engine::prepare(&lowered.program, entry)
    }
    .map_err(|error| format!("bytecode preparation error: {error}"))?;
    Ok(PreparedPhrase {
        prepared,
        module: checked.module,
        signature: checked.signature,
        is_task: checked.is_task,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::repl::view::{CodeViewKind, parse_view_args};

    #[test]
    fn inspect_session_binding_and_round_trip_the_edit_command() {
        let mut session = Session::with_target("vm");
        session
            .enter("double : Int -> Int\nlet double n = n * 2")
            .expect("define double in the session");
        let phrase = "double\n  10";
        let options = CodeViewOptions {
            profile: ViewProfile::Debug,
            ..CodeViewOptions::default()
        };
        let report = BytecodeView::compile(&mut session, phrase, options, false)
            .expect("inspect the current session");
        assert_eq!(report.signature.as_deref(), Some("Int"));
        assert!(!report.release);
        assert!(report.raw_text(ViewScope::All).contains("<Repl.P1.double>"));
        assert_eq!(session.phrase_log().len(), 1);
        assert!(session.type_of_expr("it").is_err(), "view must not bind it");

        let command = report.edit_input(ViewScope::All);
        let (source, restored) = parse_view_args(CodeViewKind::Bytecode, &command[3..])
            .expect("the editor accepts the reconstructed command");
        assert_eq!(source, phrase);
        assert_eq!(restored.scope, ViewScope::All);
        assert_eq!(restored.profile, ViewProfile::Debug);
    }
}
