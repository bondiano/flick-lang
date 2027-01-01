//! Client-compiling [`ReplEngine`] attached to a live [`flick_vm::attach::AttachServer`].

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::time::Duration;

use flick_core::diagnostics::Diagnostic;
use flick_core::iface::Interface;
use flick_core::implicit_packages::STD;
use flick_core::ir::memory::Name as MemoryName;
use flick_core::repl::{
    AttachedModuleSpec, DependencyQuery, PrintOptions, PrintableValue, ReplCompletion, SearchLimit,
    Session,
};
use flick_core::types::{implicit_package_of, show_signature};
use flick_vm::attach::{AttachGlobalInfo, decode_bytes_b64, decode_cbor_b64};
use flick_vm::sandbox::verify_image_bytes;

use super::client::AttachClient;
use super::debugger::Control;
use crate::builtins;
use crate::repl::config::RedefMode;
use crate::repl::debug_command::DebugCommand;
use crate::repl::engine::{
    EngineResponse, FixPreview, ReloadMode, ReloadOutcome, ReplEngine, StructuredDiag,
    extract_structured_diags_with_sources,
};
use crate::repl::output::DEFAULT_MAX_VALUE_BYTES;
use crate::repl::tui::{DebugAction, DebugReply};
use crate::repl::view::{CodeViewKind, CodeViewOptions, render_code_view};
use crate::repl::vm_engine_compare::VmPhrasePlan;
use crate::repl::vm_errors;

/// REPL engine that typechecks and compiles phrases locally against remote interfaces
/// and executes verified bytecode at safe points inside the attached VM process.
pub struct AttachReplEngine {
    pub(super) client: AttachClient,
    pub(super) control: Option<Control>,
    pub(super) session: Session,
    pub(super) known_globals: BTreeSet<MemoryName>,
    pub(super) print_options: PrintOptions,
    pub(super) max_value_bytes: usize,
    pub(super) redef_mode: RedefMode,
    pub(super) startup_notice: Option<String>,
    pub(super) last_printable: Option<PrintableValue>,
    pub(super) last_diagnostics: Vec<StructuredDiag>,
}

impl AttachReplEngine {
    /// Connects to `raw_addr`, fetches remote module interfaces, and seeds a local
    /// typechecking [`Session`] focused on the process entry module.
    pub fn connect(
        raw_addr: &str,
        token_file: Option<&Path>,
        print_options: PrintOptions,
    ) -> Result<Self, String> {
        if let Err(diag) = builtins::prepare_in(false) {
            return Err(format!("cannot prepare standard library: {}", diag.message));
        }
        let mut client = AttachClient::connect(raw_addr, token_file)?;
        let desc = client.describe()?;

        let mut specs = Vec::with_capacity(desc.modules.len());
        for mod_info in &desc.modules {
            let interface: Interface =
                decode_cbor_b64(&mod_info.interface_b64, "module.interface")?;
            let declarations: Interface =
                decode_cbor_b64(&mod_info.declarations_b64, "module.declarations")?;
            specs.push(AttachedModuleSpec {
                name: mod_info.name.clone(),
                interface,
                declarations,
                package: mod_info.package.clone(),
            });
        }

        let known_globals: BTreeSet<MemoryName> = desc.known_globals.into_iter().collect();
        let used_mods: Vec<String> = known_globals
            .iter()
            .map(|g| g.module.clone())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();

        let mut session = Session::with_target("vm");
        // phrases see the official packages the attached program runs modules of
        let used_packages = used_mods.iter().filter_map(|m| implicit_package_of(m));
        session.select_packages(used_packages.chain([STD]));
        session.seed_attached_modules(&specs);
        if let Some(entry_mod) = &desc.entry_module {
            let _ = session.set_active_module(Some(entry_mod));
        }
        session.advance_phrase_offset_past(&used_mods);
        session.add_qualified_module_imports(&used_mods);

        let startup_notice = Some(format!(
            "attached to {} ({} modules, {} globals)",
            client.endpoint_label(),
            desc.modules.len(),
            desc.globals.len()
        ));

        Ok(Self {
            client,
            control: None,
            session,
            known_globals,
            print_options,
            max_value_bytes: DEFAULT_MAX_VALUE_BYTES,
            redef_mode: RedefMode::default(),
            startup_notice,
            last_printable: None,
            last_diagnostics: Vec::new(),
        })
    }

    pub(super) fn render_diagnostics(&self, diagnostics: &[Diagnostic]) -> String {
        vm_errors::render_diagnostics(&self.session, diagnostics, self.print_options.color)
    }

    pub(super) fn extra_declarations(&self) -> Vec<Interface> {
        self.session.attached_declarations()
    }
}

impl ReplEngine for AttachReplEngine {
    fn set_timeout(&mut self, timeout: Option<Duration>) {
        self.client.limit = timeout;
    }

    fn eval(&mut self, input: &str, interrupt: Arc<AtomicBool>) -> EngineResponse {
        self.last_printable = None;
        self.last_diagnostics.clear();
        if self.redef_mode == RedefMode::Hotswap && self.session.is_existing_value_redef(input) {
            return self.redef_impl(input);
        }
        let plan = match self.session.enter(input) {
            Ok(accepted) => VmPhrasePlan::from_accepted(accepted),
            Err(diagnostics) => {
                self.last_diagnostics =
                    extract_structured_diags_with_sources(self.session.sources(), &diagnostics);
                return EngineResponse::Error {
                    stdout: String::new(),
                    message: self.render_diagnostics(&diagnostics),
                };
            }
        };
        if plan.let_bang.is_some() {
            self.eval_attached_let_bang(plan, &interrupt)
        } else if plan.expression {
            self.eval_attached_expression(plan, &interrupt)
        } else {
            self.eval_attached_declarations(plan, &interrupt)
        }
    }

    fn handle(&mut self, _expr: &str, _interrupt: Arc<AtomicBool>) -> EngineResponse {
        EngineResponse::Error {
            stdout: String::new(),
            message: "`:handle` is unavailable on an attached REPL; wrap the expression in `handle` directly".to_owned(),
        }
    }

    fn provide(&mut self, _expr: &str, _interrupt: Arc<AtomicBool>) -> EngineResponse {
        EngineResponse::Error {
            stdout: String::new(),
            message: "`:provide` is unavailable on an attached REPL; wrap the expression in `provide` directly".to_owned(),
        }
    }

    fn spawn_bg(&mut self, _expr: &str) -> EngineResponse {
        EngineResponse::Error {
            stdout: String::new(),
            message: "`:bg` is unavailable on an attached REPL".to_owned(),
        }
    }

    fn list_jobs(&self) -> Vec<String> {
        Vec::new()
    }

    fn kill_job(&mut self, _id: u64) -> EngineResponse {
        EngineResponse::Error {
            stdout: String::new(),
            message: "`:kill` is unavailable on an attached REPL".to_owned(),
        }
    }

    fn type_of(&mut self, expr: &str) -> EngineResponse {
        match self.session.type_of_expr(expr) {
            Ok(ty) => EngineResponse::Output {
                stdout: String::new(),
                result: Some(show_signature(&ty)),
            },
            Err(diagnostics) => EngineResponse::Error {
                stdout: String::new(),
                message: self.render_diagnostics(&diagnostics),
            },
        }
    }

    fn kind_of(&mut self, ty: &str) -> EngineResponse {
        match self.session.kind_report(ty) {
            Ok(text) => EngineResponse::Output {
                stdout: String::new(),
                result: Some(text),
            },
            Err(diagnostics) => EngineResponse::Error {
                stdout: String::new(),
                message: self.render_diagnostics(&diagnostics),
            },
        }
    }

    fn info_of(&mut self, name: &str) -> EngineResponse {
        match self.session.info_of(name) {
            Ok(text) => EngineResponse::Output {
                stdout: String::new(),
                result: Some(text),
            },
            Err(diagnostics) => EngineResponse::Error {
                stdout: String::new(),
                message: self.render_diagnostics(&diagnostics),
            },
        }
    }

    fn dependencies(&mut self, query: DependencyQuery, name: &str) -> EngineResponse {
        match self.session.dependencies(query, name) {
            Ok(text) => EngineResponse::Output {
                stdout: String::new(),
                result: Some(text),
            },
            Err(diagnostics) => EngineResponse::Error {
                stdout: String::new(),
                message: self.render_diagnostics(&diagnostics),
            },
        }
    }

    fn browse(&mut self, module: &str) -> EngineResponse {
        let trimmed = module.trim();
        if trimmed.is_empty() {
            return match self.client.list_globals(None) {
                Ok(listing) => EngineResponse::Output {
                    stdout: String::new(),
                    result: Some(format_attached_listing(
                        &listing.modules,
                        &listing.globals,
                        self.session.active_module(),
                    )),
                },
                Err(message) => EngineResponse::Error {
                    stdout: String::new(),
                    message,
                },
            };
        }
        match self.session.browse_module(trimmed) {
            Ok(text) => EngineResponse::Output {
                stdout: String::new(),
                result: Some(text),
            },
            Err(diagnostics) => EngineResponse::Error {
                stdout: String::new(),
                message: self.render_diagnostics(&diagnostics),
            },
        }
    }

    fn list_scope(&mut self, query: &str) -> EngineResponse {
        EngineResponse::Output {
            stdout: String::new(),
            result: Some(self.session.list_scope(query)),
        }
    }

    fn doc_of(&mut self, name: &str) -> EngineResponse {
        let options = self.print_options;
        match self.session.doc_of(name, &options) {
            Ok(text) => EngineResponse::Output {
                stdout: String::new(),
                result: Some(text),
            },
            Err(diagnostics) => EngineResponse::Error {
                stdout: String::new(),
                message: self.render_diagnostics(&diagnostics),
            },
        }
    }

    fn search(&mut self, query: &str, limit: SearchLimit) -> EngineResponse {
        match self.session.search_formatted(query, limit) {
            Ok(text) => EngineResponse::Output {
                stdout: String::new(),
                result: Some(text),
            },
            Err(diagnostics) => EngineResponse::Error {
                stdout: String::new(),
                message: self.render_diagnostics(&diagnostics),
            },
        }
    }

    fn code_view(
        &mut self,
        kind: CodeViewKind,
        expr: &str,
        options: CodeViewOptions,
    ) -> EngineResponse {
        render_code_view(
            &mut self.session,
            kind,
            expr,
            options,
            false,
            self.print_options.color,
        )
    }

    fn prepare_fix(&self) -> FixPreview {
        vm_errors::prepare_fix(&self.session, self.print_options.color)
    }

    fn set_print_options(&mut self, options: PrintOptions) {
        self.print_options = options;
    }

    fn set_max_value_bytes(&mut self, max_bytes: usize) {
        self.max_value_bytes = max_bytes;
    }

    fn take_last_printable(&mut self) -> Option<PrintableValue> {
        self.last_printable.take()
    }

    fn complete(&self, input: &str, at: u32, dotted: bool) -> Vec<ReplCompletion> {
        self.session.complete_pending(input, at, dotted)
    }

    fn set_redef_mode(&mut self, mode: RedefMode) {
        self.redef_mode = mode;
    }

    fn redef_mode(&self) -> RedefMode {
        self.redef_mode
    }

    fn set_module(&mut self, module: &str) -> EngineResponse {
        let arg = module.trim();
        if arg == "-" || arg.eq_ignore_ascii_case("none") {
            let _ = self.session.set_active_module(None);
            return EngineResponse::Output {
                stdout: String::new(),
                result: Some("returned to Repl scope".to_owned()),
            };
        }
        if arg.is_empty() {
            return EngineResponse::Output {
                stdout: String::new(),
                result: Some(
                    self.session
                        .active_module()
                        .map_or_else(|| "Repl (no module focused)".to_owned(), str::to_owned),
                ),
            };
        }
        match self.session.set_active_module(Some(arg)) {
            Ok(Some(focused)) => EngineResponse::Output {
                stdout: String::new(),
                result: Some(format!("focused module {focused}")),
            },
            Ok(None) => EngineResponse::Output {
                stdout: String::new(),
                result: Some("returned to Repl scope".to_owned()),
            },
            Err(message) => EngineResponse::Error {
                stdout: String::new(),
                message,
            },
        }
    }

    fn active_module(&self) -> Option<String> {
        self.session.active_module().map(str::to_owned)
    }

    fn reload(&mut self, _mode: ReloadMode) -> ReloadOutcome {
        ReloadOutcome::Error {
            diagnostics: Vec::new(),
            message:
                "`:reload` is unavailable on an attached REPL; use `:redef` to hot-swap definitions"
                    .to_owned(),
            already_reported: false,
        }
    }

    fn redef(&mut self, decl: &str) -> EngineResponse {
        self.redef_impl(decl)
    }

    fn migrate(&mut self, cell: &str, expr: &str) -> EngineResponse {
        self.migrate_impl(cell, expr)
    }

    fn save_image(&mut self, path: &Path) -> EngineResponse {
        let resp = match self.client.save_image(None) {
            Ok(resp) => resp,
            Err(message) => {
                return EngineResponse::Error {
                    stdout: String::new(),
                    message,
                };
            }
        };
        let bytes = match decode_bytes_b64(&resp.image_b64, "saveImage.image") {
            Ok(bytes) => bytes,
            Err(message) => {
                return EngineResponse::Error {
                    stdout: String::new(),
                    message,
                };
            }
        };
        if let Err(err) = verify_image_bytes(&bytes) {
            return EngineResponse::Error {
                stdout: String::new(),
                message: format!("saved VM image failed verification: {err}"),
            };
        }
        if let Some(parent) = path.parent()
            && !parent.as_os_str().is_empty()
            && let Err(err) = fs::create_dir_all(parent)
        {
            return EngineResponse::Error {
                stdout: String::new(),
                message: format!("failed to create `{}`: {err}", parent.display()),
            };
        }
        if let Err(err) = fs::write(path, &bytes) {
            return EngineResponse::Error {
                stdout: String::new(),
                message: format!("failed to write `{}`: {err}", path.display()),
            };
        }
        let mut summary = format!(
            "saved VM image to {} ({} bytes, {} modules, {} initialized globals)",
            path.display(),
            bytes.len(),
            resp.module_count,
            resp.global_count
        );
        if !resp.skipped_resources.is_empty() {
            let skipped: Vec<String> = resp
                .skipped_resources
                .iter()
                .map(|r| format!("{} ({})", r.name, r.kind))
                .collect();
            summary.push_str("; skipped host resources (not serialized; reopen on restart): ");
            summary.push_str(&skipped.join(", "));
        }
        EngineResponse::Output {
            stdout: String::new(),
            result: Some(summary),
        }
    }

    fn load_image(&mut self, _path: &Path) -> EngineResponse {
        EngineResponse::Error {
            stdout: String::new(),
            message: "`:image load` is unavailable on an attached REPL; restart the process with `flick run --target vm <path.fvm>`".to_owned(),
        }
    }

    fn take_startup_notice(&mut self) -> Option<String> {
        self.startup_notice.take()
    }

    fn backend_name(&self) -> &'static str {
        "vm-attach"
    }

    fn list_backends(&self) -> String {
        format!("* vm-attach ({})", self.client.endpoint_label())
    }

    fn last_diagnostics(&self) -> Vec<StructuredDiag> {
        self.last_diagnostics.clone()
    }

    fn debug_action(&mut self, _action: DebugAction) -> DebugReply {
        Err("stepping is unavailable on an attached REPL".to_owned())
    }

    fn debugger(&mut self, command: DebugCommand, interrupt: Arc<AtomicBool>) -> EngineResponse {
        self.last_diagnostics.clear();
        self.control_program(command, &interrupt)
    }

    fn debug_location(&self) -> Option<String> {
        self.control.as_ref()?.location.clone()
    }

    fn shutdown(&mut self) -> Result<(), String> {
        Ok(())
    }
}

fn format_attached_listing(
    modules: &[String],
    globals: &[AttachGlobalInfo],
    focused: Option<&str>,
) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "Modules ({}): {}", modules.len(), modules.join(", "));
    let shown: Vec<&AttachGlobalInfo> = if let Some(focus) = focused {
        let in_focus: Vec<&AttachGlobalInfo> =
            globals.iter().filter(|g| g.module == focus).collect();
        if in_focus.is_empty() {
            globals.iter().collect()
        } else {
            let _ = writeln!(out, "Globals in {focus}:");
            in_focus
        }
    } else {
        globals.iter().collect()
    };
    for g in shown {
        let prefix = if focused == Some(g.module.as_str()) {
            g.name.clone()
        } else {
            format!("{}.{}", g.module, g.name)
        };
        match &g.signature {
            Some(sig) => {
                let _ = writeln!(out, "  {prefix} : {sig}");
            }
            None => {
                let _ = writeln!(out, "  {prefix}");
            }
        }
    }
    out.trim_end().to_owned()
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::thread;
    use std::time::Duration;

    use flick_core::repl::PrintOptions;
    use flick_vm::attach::{AttachConfig, AttachServer};
    use flick_vm::session::VmSession;

    use super::AttachReplEngine;
    use crate::repl::debug_command::{BreakTarget, DebugCommand, NEEDS_VM};
    use crate::repl::engine::{EngineResponse, ReplEngine};

    struct StopOnDrop(Arc<AtomicBool>);

    impl Drop for StopOnDrop {
        fn drop(&mut self) {
            self.0.store(true, Ordering::Release);
        }
    }

    #[test]
    fn a_server_without_a_running_main_gives_no_control_and_tcp_uris_are_accepted() {
        let server = AttachServer::bind(AttachConfig::tcp("127.0.0.1:0", None)).expect("bind tcp");
        let (addr, token_path) = server.endpoint().tcp_info().expect("tcp info");
        let token_path = token_path.to_path_buf();

        let stop = Arc::new(AtomicBool::new(false));
        let stop_bg = Arc::clone(&stop);
        let srv_thread = thread::spawn(move || {
            let mut session = VmSession::new();
            while !stop_bg.load(Ordering::Acquire) {
                if session.service_attach_pending(&server, None) == 0 {
                    thread::sleep(Duration::from_millis(2));
                }
            }
            let _ = session.shutdown();
        });
        let guard = StopOnDrop(Arc::clone(&stop));

        // `tcp:host:port` without `//` is an address too.
        let mut engine = AttachReplEngine::connect(
            &format!("tcp:{addr}"),
            Some(&token_path),
            PrintOptions::plain(),
        )
        .expect("attach via tcp:host:port");

        let interrupt = Arc::new(AtomicBool::new(false));
        for cmd in [
            DebugCommand::Break(BreakTarget::Error),
            DebugCommand::Breaks,
        ] {
            match engine.debugger(cmd, Arc::clone(&interrupt)) {
                EngineResponse::Error { message, .. } => {
                    assert!(
                        message.contains("no program runs here"),
                        "unexpected debugger error: {message}"
                    );
                    assert!(
                        !message.contains(NEEDS_VM),
                        "attached VM must not claim `{NEEDS_VM}`: {message}"
                    );
                }
                other => panic!("expected Error from attached debugger, got {other:?}"),
            }
        }

        // Disconnect first client, then verify `tcp://host:port` connects cleanly too.
        drop(engine);
        let mut connected_v2 = Err("not attempted".to_owned());
        for _ in 0..50 {
            connected_v2 = AttachReplEngine::connect(
                &format!("tcp://{addr}"),
                Some(&token_path),
                PrintOptions::plain(),
            );
            if connected_v2.is_ok() {
                break;
            }
            thread::sleep(Duration::from_millis(10));
        }
        let _engine2 = connected_v2.expect("attach via tcp://host:port");

        drop(guard);
        srv_thread.join().expect("server thread");
    }
}
