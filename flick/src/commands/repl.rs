//! `flick repl`: interactive REPL session driven by a backend-neutral [`ReplEngine`].

mod one_shot;

use std::env;
use std::io::{self, IsTerminal as _};
use std::path::{self, Path, PathBuf};
use std::process::ExitCode;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::time::Duration;

use flick_core::diagnostics::{Code, Diagnostic, Severity, codes, render};
#[cfg(feature = "vm")]
use flick_core::ir::identity::parse_code;
use flick_core::project;
use flick_core::repl::PrintOptions;
use flick_core::source::SourceMap;
use signal_hook::consts::SIGINT;
use signal_hook::flag;

use self::one_shot::{finish_action, one_shot_options};
use crate::args::{Color, DiagnosticsFormat, GlobalArguments, ReplArguments};
use crate::repl::LoopOptions;
use crate::repl::backend_switch::{
    BackendResolver, SwitchingReplEngine, resolve_cli_backend_with_project,
};
#[cfg(feature = "vm")]
use crate::repl::config::Pinning;
use crate::repl::config::ProjectContext;
use crate::repl::listen::connect::{self, ConnectAction, ConnectOptions};
use crate::repl::output::current_terminal_width;
use crate::repl::transcript::Pins;
use crate::repl::{self};
use crate::report;
use crate::sources::FsHost;
use crate::vm;

const DEFAULT_EVAL_TIMEOUT: Duration = Duration::from_secs(60);

/// Runs `flick repl`.
pub fn repl(options: &ReplArguments, global: &GlobalArguments) -> ExitCode {
    if options.attach_token_file.is_some() && options.attach.is_none() {
        return usage_error(
            options,
            global,
            codes::P007,
            "`--attach-token-file` requires `--attach`",
        );
    }

    let project_root = repl::listen::resolve_project_root(global.project.as_deref().map(Path::new));

    let batch = match one_shot_options(options, global) {
        Ok(batch) => batch,
        Err(message) => return usage_error(options, global, codes::P007, message),
    };
    if let Some(connect_raw) = options.connect.as_deref() {
        let target = repl::listen::parse_listen_target(connect_raw);
        return finish_action(connect::run_connect(&target, &project_root, &batch), &batch);
    }

    run_local_session(options, global, batch, &project_root)
}

fn run_local_session(
    options: &ReplArguments,
    global: &GlobalArguments,
    mut batch: ConnectOptions,
    project_root: &Path,
) -> ExitCode {
    let target = options.target.as_deref().unwrap_or("vm");
    let vm_flag = [
        ("--runtime", options.runtime.is_some()),
        ("--store", options.store.is_some()),
        ("--capabilities", options.capabilities.is_some()),
    ]
    .into_iter()
    .find_map(|(flag, set)| set.then_some(flag));
    if let Some(flag) = vm_flag.filter(|_| target != "vm") {
        let message = format!("`flick repl {flag}` requires `--target vm`");
        return usage_error(options, global, codes::P012, &message);
    }
    let stdin = io::stdin();
    let eval_mode = batch.action != ConnectAction::Interactive;
    let listen_mode = options.listen.is_some();
    let interactive = !eval_mode && !listen_mode && options.replay.is_none() && stdin.is_terminal();
    let mut stdout = io::stdout();
    let mut stderr = io::stderr();
    let color = !batch.json && resolve_repl_color(global.color, interactive, stdout.is_terminal());
    let print_options = PrintOptions::plain()
        .with_width(current_terminal_width())
        .with_color(color);

    if let Some(attach_raw) = options.attach.as_deref() {
        return run_attach_mode(
            attach_raw,
            target,
            options,
            global,
            print_options,
            color,
            interactive,
        );
    }

    if let Some(path) = options.replay.as_deref() {
        return run_replay_mode(path, target, options, global, print_options);
    }

    let explicit_project = global.project.as_deref().map(PathBuf::from);
    let mut engine = match open_repl_engine(
        target,
        explicit_project,
        options,
        global,
        print_options,
        None,
    ) {
        Ok(engine) => engine,
        Err(code) => return code,
    };

    if let Some(listen_raw) = options.listen.as_deref() {
        return run_listen_mode(engine, listen_raw, project_root, options.watch);
    }

    let interrupt = Arc::new(AtomicBool::new(false));
    let _ = flag::register(SIGINT, Arc::clone(&interrupt));

    if eval_mode
        && (batch.json
            || batch.timeout.is_some()
            || options.eval.is_empty()
            || options.eval.iter().any(|arg| arg == "-"))
    {
        batch.timeout.get_or_insert(DEFAULT_EVAL_TIMEOUT);
        return finish_action(connect::run_local(&mut engine, &batch, &interrupt), &batch);
    }

    if eval_mode {
        let loop_opts = batch_loop_options(options, global, color, Some(DEFAULT_EVAL_TIMEOUT));
        return finish_repl_summary(repl::run_eval_phrases(
            &mut engine,
            &options.eval,
            &mut stdout,
            &mut stderr,
            &loop_opts,
            &interrupt,
        ));
    }

    if interactive {
        #[cfg(feature = "vm")]
        if target == "vm" {
            repl::worker::prewarm_builtins();
        }
        return run_interactive_mode(
            &mut engine,
            options,
            global,
            color,
            &interrupt,
            &mut stdout,
            &mut stderr,
        );
    }

    let loop_opts = batch_loop_options(options, global, color, None);
    finish_repl_summary(repl::run_loop(
        &mut engine,
        stdin.lock(),
        &mut stdout,
        &mut stderr,
        &loop_opts,
        &interrupt,
    ))
}

fn batch_loop_options(
    options: &ReplArguments,
    global: &GlobalArguments,
    color: bool,
    timeout: Option<Duration>,
) -> LoopOptions {
    LoopOptions {
        interactive: false,
        keep_going: options.keep_going,
        color,
        timeout,
        diagnostics: global.diagnostics,
    }
}

fn absolute(path: &Path) -> PathBuf {
    path::absolute(path).unwrap_or_else(|_| path.to_path_buf())
}

fn render_startup_error(
    options: &ReplArguments,
    global: &GlobalArguments,
    sources: &SourceMap,
    diagnostics: &[Diagnostic],
) {
    if options.format == Some(DiagnosticsFormat::Json) {
        let events: Vec<_> = render::json_events(sources, diagnostics).collect();
        let message = render::render_human(sources, diagnostics, false);
        println!(
            "{}",
            serde_json::json!({
                "status":"error","ok":false, "stdout":"", "stderr":message,
                "error":message, "diagnostics":events
            })
        );
    } else {
        report::render(global, sources, diagnostics);
    }
}

/// Reports a flag combination `flick repl` cannot run and exits with 2.
fn usage_error(
    options: &ReplArguments,
    global: &GlobalArguments,
    code: Code,
    message: &str,
) -> ExitCode {
    let diag = Diagnostic::new(code, Severity::Error, message);
    render_startup_error(options, global, &SourceMap::default(), &[diag]);
    ExitCode::from(2)
}

fn run_interactive_mode(
    engine: &mut SwitchingReplEngine,
    options: &ReplArguments,
    global: &GlobalArguments,
    color: bool,
    interrupt: &Arc<AtomicBool>,
    stdout: &mut io::Stdout,
    stderr: &mut io::Stderr,
) -> ExitCode {
    let start_dir = global
        .project
        .as_deref()
        .map(PathBuf::from)
        .or_else(|| env::current_dir().ok());
    let project_root = start_dir
        .as_deref()
        .and_then(repl::history::find_project_root);
    let interactive_opts = repl::editor::InteractiveOptions {
        project_root,
        color,
        watch: options.watch,
        diagnostics: global.diagnostics,
    };
    match repl::editor::run_interactive_loop(engine, stdout, stderr, interrupt, &interactive_opts) {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("repl I/O error: {err}");
            ExitCode::from(1)
        }
    }
}

fn run_attach_mode(
    attach_raw: &str,
    target: &str,
    options: &ReplArguments,
    global: &GlobalArguments,
    print_options: PrintOptions,
    color: bool,
    interactive: bool,
) -> ExitCode {
    if target != "vm" {
        let diag = Diagnostic::new(
            codes::P012,
            Severity::Error,
            "`flick repl --attach` requires `--target vm`",
        );
        render_startup_error(options, global, &SourceMap::default(), &[diag]);
        return ExitCode::from(2);
    }
    #[cfg(not(feature = "vm"))]
    {
        let _ = (attach_raw, options, print_options, color, interactive);
        let diag = vm::disabled_diagnostic();
        render_startup_error(options, global, &SourceMap::default(), &[diag]);
        ExitCode::from(2)
    }
    #[cfg(feature = "vm")]
    {
        repl::attach::run_attach_repl(
            attach_raw,
            options.attach_token_file.as_deref(),
            options,
            global,
            print_options,
            color,
            interactive,
        )
    }
}

fn run_replay_mode(
    path: &Path,
    target: &str,
    options: &ReplArguments,
    global: &GlobalArguments,
    print_options: PrintOptions,
) -> ExitCode {
    let interrupt = Arc::new(AtomicBool::new(false));
    let _ = flag::register(SIGINT, Arc::clone(&interrupt));
    // The transcript's own files make the project, so `--project` does not apply.
    // A relative `--store` names a directory of the working directory, which
    // the replay leaves for its temporary project.
    let store = options.store.as_deref().map(absolute);
    repl::replay::run_replay(
        path,
        |pins| {
            // the flags override the transcript's directives
            let pins = &Pins {
                store: store.or_else(|| pins.store.clone()),
                capabilities: options
                    .capabilities
                    .clone()
                    .or_else(|| pins.capabilities.clone()),
                ..pins.clone()
            };
            if !pins.codes.is_empty() && target != "vm" {
                let message = "a transcript with `-- code:` lines runs on `--target vm`";
                return Err(usage_error(options, global, codes::P012, message));
            }
            if !pins.codes.is_empty() && pins.store.is_none() {
                let message = "`-- code:` needs a `-- store:` line or `--store`";
                return Err(usage_error(options, global, codes::P071, message));
            }
            open_repl_engine(target, None, options, global, print_options, Some(pins))
        },
        &mut io::stdout(),
        &mut io::stderr(),
        &interrupt,
    )
}

fn run_listen_mode(
    engine: SwitchingReplEngine,
    listen_raw: &str,
    project_root: &Path,
    watch: bool,
) -> ExitCode {
    let listen_target = repl::listen::parse_listen_target(listen_raw);
    match repl::listen::serve_listen(engine, &listen_target, project_root, watch) {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("repl server error: {err}");
            ExitCode::from(1)
        }
    }
}

fn open_repl_engine(
    target: &str,
    explicit_project: Option<PathBuf>,
    options: &ReplArguments,
    global: &GlobalArguments,
    print_options: PrintOptions,
    pins: Option<&Pins>,
) -> Result<SwitchingReplEngine, ExitCode> {
    let start_dir = env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let project_context = ProjectContext::new(start_dir, explicit_project);
    if let Some(explicit) = project_context.explicit_project.as_deref() {
        let host = FsHost::without_backends_in(project_context.start_dir.clone());
        let mut sources = SourceMap::default();
        if let Err(diagnostic) = project::discover(
            &host,
            &mut sources,
            &project_context.start_dir,
            Some(explicit),
        ) {
            let diagnostics = [diagnostic];
            render_startup_error(options, global, &sources, &diagnostics);
            return Err(report::exit_code(&diagnostics));
        }
    }
    let resolver_ctx = project_context.clone();
    let resolver: BackendResolver = Box::new(move |name, opts| {
        resolve_cli_backend_with_project(name, opts, Some(&resolver_ctx))
    });

    if target == "vm" {
        start_vm_engine(
            options,
            global,
            print_options,
            project_context,
            resolver,
            pins,
        )
    } else {
        match resolve_cli_backend_with_project(target, print_options, Some(&project_context)) {
            Ok(backend_engine) => {
                #[cfg(feature = "vm")]
                let vm_context = vm_project_context(
                    project_context.start_dir.clone(),
                    project_context.explicit_project.clone(),
                    options,
                    &mut SourceMap::default(),
                    None,
                )
                .map_err(|diag| diag.message);
                let engine = SwitchingReplEngine::new_backend_with_project(
                    backend_engine,
                    print_options,
                    resolver,
                    project_context,
                );
                // Defer VM configuration errors until a component session
                // requests the VM via `:backend vm` or `:compare`.
                #[cfg(feature = "vm")]
                let engine = engine.with_vm_context(vm_context);
                Ok(engine)
            }
            Err(message) => {
                let diag = Diagnostic::new(codes::P012, Severity::Error, message);
                render_startup_error(options, global, &SourceMap::default(), &[diag]);
                Err(ExitCode::from(2))
            }
        }
    }
}

fn start_vm_engine(
    options: &ReplArguments,
    global: &GlobalArguments,
    print_options: PrintOptions,
    project_context: ProjectContext,
    resolver: BackendResolver,
    pins: Option<&Pins>,
) -> Result<SwitchingReplEngine, ExitCode> {
    #[cfg(not(feature = "vm"))]
    {
        let _ = (options, print_options, project_context, resolver, pins);
        let diag = vm::disabled_diagnostic();
        render_startup_error(options, global, &SourceMap::default(), &[diag]);
        Err(ExitCode::from(2))
    }

    #[cfg(feature = "vm")]
    {
        match vm::resolve_tier(options.vm_tier.as_deref().or(Some("reference")), None) {
            Ok(vm::VmTier::Reference) => {}
            Ok(vm::VmTier::Engine | vm::VmTier::EngineNative) => {
                let diag = Diagnostic::new(
                    codes::P012,
                    Severity::Error,
                    "`flick repl --vm-tier engine` is not supported yet; use `--vm-tier reference`",
                );
                render_startup_error(options, global, &SourceMap::default(), &[diag]);
                return Err(ExitCode::from(2));
            }
            Err(diagnostics) => {
                render_startup_error(options, global, &SourceMap::default(), &diagnostics);
                return Err(report::exit_code(&diagnostics));
            }
        }
        let mut sources = SourceMap::default();
        let project_context = vm_project_context(
            project_context.start_dir,
            project_context.explicit_project,
            options,
            &mut sources,
            pins,
        )
        .map_err(|diag| {
            render_startup_error(options, global, &sources, &[diag]);
            ExitCode::from(2)
        })?;
        Ok(SwitchingReplEngine::new_vm_with_project(
            print_options,
            resolver,
            project_context,
        ))
    }
}

#[cfg(feature = "vm")]
fn vm_project_context(
    start_dir: PathBuf,
    explicit_project: Option<PathBuf>,
    options: &ReplArguments,
    sources: &mut SourceMap,
    pins: Option<&Pins>,
) -> Result<ProjectContext, Diagnostic> {
    let host = FsHost::without_backends_in(start_dir.clone());
    let project = project::discover(&host, sources, &start_dir, explicit_project.as_deref());
    // Discovery errors are reported by the project loader, which keeps
    // the REPL open so the user can fix the project and reload it.
    let runtime = vm::resolve_runtime(
        options.runtime.as_deref(),
        project.as_ref().ok().and_then(Option::as_ref),
    )?;
    // a replay has merged the flags into its transcript's pins
    let pinning = match pins {
        Some(pins) => Pinning {
            store: pins.store.clone(),
            codes: (pins.codes.iter())
                .filter_map(|(_, code)| parse_code(code))
                .collect(),
            capabilities: pins.capabilities.clone(),
        },
        None => Pinning {
            store: options.store.as_deref().map(absolute),
            codes: Vec::new(),
            capabilities: options.capabilities.clone(),
        },
    };
    Ok(ProjectContext {
        start_dir,
        explicit_project,
        runtime,
        pinning,
    })
}

fn resolve_repl_color(color: Color, interactive: bool, stdout_tty: bool) -> bool {
    match color {
        Color::Always => true,
        Color::Never => false,
        Color::Auto => {
            interactive
                && stdout_tty
                && env::var_os("NO_COLOR").is_none()
                && env::var("TERM").ok().as_deref() != Some("dumb")
        }
    }
}

fn finish_repl_summary(outcome: io::Result<repl::RunSummary>) -> ExitCode {
    match outcome {
        Ok(summary) if summary.had_error => ExitCode::from(1),
        Ok(_) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("repl I/O error: {err}");
            ExitCode::from(1)
        }
    }
}
