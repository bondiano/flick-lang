use std::env;
use std::ffi::OsString;
use std::path::PathBuf;
use std::process::ExitCode;

use flick_core::diagnostics::{Diagnostic, Severity, codes};
use flick_core::project::machine_induction::on_deep_stack;
use flick_core::source::SourceMap;

use crate::args::{
    AgentArguments, AgentQuery, CheckArguments, CommandArguments, Commands, GlobalArguments,
    InspectArguments, MigrateArguments, Migration, ProveArguments, Representation, StoreCommand,
};
use crate::command::{Outcome, finish as report, run_command};
use crate::commands::{
    AddLibraryCommand, Against, BuildCommand, CheckCommand, FmtCommand, MigrateCommand,
    ScaffoldCommand, Verb, Watcher,
};

mod args;
mod artifact;
mod backends;
mod builtins;
mod cache;
mod child;
mod command;
mod commands;
#[cfg(feature = "wasm-backends")]
mod component;
mod fetch;
mod fln_files;
mod lsp;
mod mcp;
mod memory_report;
mod package_cache;
mod plugins;
mod progress;
mod publish;
mod repl;
mod report;
mod revision;
mod saved;
mod session;
mod sources;
mod static_areas;
mod stdlib;
mod timings;
mod toolchain;
mod vm;
mod workspace;

/// Runs `command` again after every change of the project's files, with its
/// proof modules when `proofs`.
fn watch(run: impl Fn() -> ExitCode, global: &GlobalArguments, proofs: bool) -> ExitCode {
    let mut watcher = Watcher::of_project(global, proofs);
    loop {
        let before = watcher.settled();
        let code = run();
        timings::report(global, timings::Status::of(code == ExitCode::SUCCESS));
        // once a build has used a backend, a signal cancels it instead of ending `flick`
        while !child::interrupted() && !watcher.changed(&before) {
            watcher.pause();
        }
        if child::interrupted() {
            return ExitCode::from(130);
        }
        report::log(global, "a file changed: running again");
    }
}

/// The dependency verb of a CLI command.
fn dependency_command(cmd: Commands, offline: bool) -> Verb {
    match cmd {
        Commands::Install(o) => Verb::Install {
            locked: o.locked,
            offline,
        },
        Commands::Add(o) => Verb::Add {
            packages: o.packages,
            dev: o.dev,
        },
        Commands::Remove(o) => Verb::Remove {
            packages: o.packages,
        },
        Commands::Update(o) => Verb::Update {
            packages: o.packages,
        },
        Commands::Deps(o) => Verb::Deps { why: o.why },
        _ => unreachable!("only dependency commands"),
    }
}

fn main() -> ExitCode {
    let raw_argv: Vec<OsString> = env::args_os().collect();
    let args = match backends::options::parse_cli(&raw_argv, None) {
        backends::options::ParseOutcome::Parsed(args) => *args,
        backends::options::ParseOutcome::Exit(code) => return code,
    };
    let session_socket = args.global.session.clone().or_else(|| {
        env::var_os("FLICK_SESSION")
            .filter(|v| !v.is_empty())
            .map(PathBuf::from)
    });
    if let Some(socket) = &session_socket
        && (matches!(&args.cmd, Commands::Build(b) if !b.watch)
            || matches!(&args.cmd, Commands::Check(c) if !c.watch && !c.fix))
        && let Some(code) = session::client::try_execute(socket, &raw_argv)
    {
        return code;
    }
    builtins::keep_modules();
    let global = args.global.clone();
    // a server sets its own subscriber for its log
    if global.timings && !matches!(args.cmd, Commands::Lsp(_) | Commands::Mcp(_)) {
        timings::install();
    }
    let code = run(args, &raw_argv);
    timings::report(&global, timings::Status::of(code == ExitCode::SUCCESS));
    code
}

/// Runs the command of `args` on its project, or on each member of its workspace.
fn run(args: CommandArguments, raw_argv: &[OsString]) -> ExitCode {
    if matches!(args.cmd, Commands::Upgrade) {
        return dispatch(args);
    }
    package_cache::configure_replica(args.global.offline);
    #[cfg(feature = "vm")]
    vm::configure_remote_store(args.global.offline);
    plugins::set_offline(args.global.offline || env::var_os("CI").is_some());
    backends::allow_tools(args.global.allow_tool.clone());
    backends::set_offline(args.global.offline);
    let members = match workspace::members(&args) {
        Ok(members) => members,
        Err(outcome) => return refuse(outcome, &args),
    };
    if needs_upfront_std(&args.cmd) {
        let prepared = match &members {
            Some(members) => stdlib::prepare_members(members),
            None => stdlib::prepare(args.global.project.as_deref()),
        };
        if let Err(message) = prepared {
            let diagnostic = Diagnostic::new(codes::P034, Severity::Error, message);
            let outcome = Outcome {
                sources: SourceMap::default(),
                diagnostics: vec![diagnostic],
            };
            return refuse(outcome, &args);
        }
    }
    let prepare = match &args.cmd {
        // its first phrase runs beside the lowered modules
        Commands::Repl(_) | Commands::PrepareBuiltins { seed: Some(_) } => {
            builtins::prepare_to_lower
        }
        _ => builtins::prepare_in,
    };
    if needs_upfront_builtins(&args.cmd)
        && let Err(diagnostic) = prepare(false)
    {
        let outcome = Outcome {
            sources: SourceMap::default(),
            diagnostics: vec![diagnostic],
        };
        return refuse(outcome, &args);
    }
    let Some(members) = members else {
        return dispatch(args);
    };
    let several = members.len() > 1;
    let mut code = ExitCode::SUCCESS;
    for member in members {
        let mut args = match backends::options::parse_cli(raw_argv, Some(&member)) {
            backends::options::ParseOutcome::Parsed(args) => *args,
            backends::options::ParseOutcome::Exit(exit) => {
                if code == ExitCode::SUCCESS {
                    code = exit;
                }
                continue;
            }
        };
        if several {
            report::log(&args.global, &format!("in `{member}`"));
        }
        args.global.project = Some(member);
        let done = dispatch(args);
        if code == ExitCode::SUCCESS {
            code = done;
        }
    }
    code
}

/// Reports what stopped the command before it ran.
fn refuse(outcome: Outcome, args: &CommandArguments) -> ExitCode {
    match &args.cmd {
        Commands::Agent(options) => commands::agent::refused(options, &args.global, outcome),
        _ => report(outcome, &args.global),
    }
}

/// Commands that edit dependencies, check no module or prepare it themselves
/// need no upfront `std`.
fn needs_upfront_std(cmd: &Commands) -> bool {
    !matches!(
        cmd,
        Commands::Fmt(_)
            | Commands::New(_)
            | Commands::Init(_)
            | Commands::Clean(_)
            | Commands::Store(_)
            | Commands::Install(_)
            | Commands::Add(_)
            | Commands::Remove(_)
            | Commands::Update(_)
            | Commands::Deps(_)
            | Commands::Plugins
            | Commands::Explain(_)
            | Commands::Doctor(_)
            | Commands::Session(_)
            | Commands::External(_)
            | Commands::Inspect(InspectArguments {
                emit: Representation::Deps,
                ..
            })
            | Commands::Agent(AgentArguments {
                query: AgentQuery::Init(_) | AgentQuery::Fix(_),
                ..
            })
            | Commands::Migrate(MigrateArguments {
                migration: Migration::ExplicitStd(_),
            })
    )
}

/// Commands that prepare built-in interfaces themselves (or need none).
fn needs_upfront_builtins(cmd: &Commands) -> bool {
    !matches!(
        cmd,
        Commands::Fmt(_)
            | Commands::New(_)
            | Commands::Init(_)
            | Commands::Clean(_)
            | Commands::Store(_)
            | Commands::Build(_)
            | Commands::Check(_)
            | Commands::Prove(_)
            | Commands::Spec(_)
            | Commands::Test(_)
            | Commands::Install(_)
            | Commands::Add(_)
            | Commands::Remove(_)
            | Commands::Update(_)
            | Commands::Deps(_)
            | Commands::Pack(_)
            | Commands::Plugins
            | Commands::Explain(_)
            | Commands::Doctor(_)
            | Commands::Session(_)
            | Commands::External(_)
            | Commands::Inspect(InspectArguments {
                emit: Representation::Deps,
                ..
            })
            | Commands::Agent(AgentArguments {
                query: AgentQuery::Init(_) | AgentQuery::Fix(_),
                ..
            })
            | Commands::Migrate(MigrateArguments {
                migration: Migration::ExplicitStd(_),
            })
            // after its logging starts
            | Commands::Lsp(_)
            | Commands::Mcp(_)
    )
}

/// Runs the command on its project.
/// `flick prove`: verify proof modules and function contracts of the project,
/// or of the paths given, or compare its functions with those of a revision.
fn prove(options: &ProveArguments, global: &GlobalArguments) -> ExitCode {
    if let Some(revision) = &options.against {
        let compare = || match Against::open(revision, &options.paths, global) {
            Err(outcome) => report(outcome, global),
            Ok(against) if options.watch => watch(|| against.run(), global, false),
            Ok(against) => against.run(),
        };
        // a definition is encoded with a call for each operator of a chain
        return on_deep_stack(compare);
    }
    let Some(paths) = commands::proof_paths(&options.paths, global.project.as_deref()) else {
        return ExitCode::SUCCESS;
    };
    let options = CheckArguments {
        paths,
        watch: options.watch,
        target: None,
        environment: None,
        fix: false,
        only: Vec::new(),
    };
    let watching = options.watch;
    let command = CheckCommand::prove(options, global.project.clone());
    if watching {
        watch(|| run_command(&command, global), global, true)
    } else {
        run_command(&command, global)
    }
}

fn dispatch(args: CommandArguments) -> ExitCode {
    let global = &args.global;
    let project = global.project.as_deref();
    match args.cmd {
        Commands::Check(options) => {
            let watching = options.watch;
            let command = CheckCommand::new(options, global.project.clone());
            if watching {
                watch(|| run_command(&command, global), global, false)
            } else {
                run_command(&command, global)
            }
        }
        Commands::Prove(options) => prove(&options, global),
        Commands::Spec(command) => {
            commands::spec(&command, global).unwrap_or_else(|outcome| report(outcome, global))
        }
        Commands::Build(options) => {
            let watching = options.watch;
            let command = BuildCommand::new(
                options,
                global.project.clone(),
                Some(progress::Mode::for_cli(global)),
            );
            if watching {
                watch(|| run_command(&command, global), global, false)
            } else {
                run_command(&command, global)
            }
        }
        Commands::Fmt(options) => {
            run_command(&FmtCommand::new(options, global.project.clone()), global)
        }
        Commands::Migrate(options) => run_command(
            &MigrateCommand::new(options, global.project.clone(), global.offline),
            global,
        ),
        Commands::Test(options) => commands::test(&options, global),
        Commands::New(options) => run_command(
            &ScaffoldCommand {
                dir: options.directory.into(),
                options: options.scaffold,
                fresh: true,
                offline: global.offline,
            },
            global,
        ),
        Commands::Init(options) => run_command(
            &ScaffoldCommand {
                dir: ".".into(),
                options: options.scaffold,
                fresh: false,
                offline: global.offline,
            },
            global,
        ),
        Commands::Run(options) => commands::run(&options, global),
        Commands::Dev(options) => commands::dev(&options, global),
        Commands::Clean(options) => report(commands::clean(&options, global), global),
        Commands::Store(StoreCommand::Gc(o)) => report(vm::collect_store(&o), global),
        Commands::Add(o) if o.source().is_some() => {
            run_command(&AddLibraryCommand::new(&o, global), global)
        }
        Commands::Install(_)
        | Commands::Add(_)
        | Commands::Remove(_)
        | Commands::Update(_)
        | Commands::Deps(_) => {
            commands::deps(&dependency_command(args.cmd, global.offline), global)
        }
        Commands::Upgrade => commands::upgrade(global),
        Commands::Pack(o) => report(commands::pack(&o, global), global),
        Commands::Plugins => report(commands::plugins(global), global),
        Commands::Diff(o) => {
            commands::diff(&o, global).unwrap_or_else(|outcome| report(outcome, global))
        }
        Commands::Doc(o) => report(commands::doc(&o, project), global),
        Commands::Explain(o) => report(commands::explain(&o), global),
        Commands::Expand(o) => report(commands::expand(&o, project), global),
        Commands::Doctor(o) => report(commands::doctor(&o, global), global),
        Commands::Agent(o) => commands::agent::agent(&o, global),
        Commands::Inspect(o) => report(commands::inspect(&o, project), global),
        Commands::InspectBatch(o) => report(commands::inspect_batch(&o), global),
        // every command prepares them before it is dispatched
        Commands::PrepareBuiltins { seed: None } => ExitCode::SUCCESS,
        Commands::PrepareBuiltins { seed: Some(dir) } => match builtins::write_seed(&dir) {
            Ok(()) => ExitCode::SUCCESS,
            Err(problem) => {
                eprintln!("flick: {problem}");
                ExitCode::FAILURE
            }
        },
        Commands::Lsp(_) => lsp::serve(),
        Commands::Mcp(o) => mcp::serve(&o, global),
        Commands::Repl(o) => commands::repl(&o, global),
        Commands::Session(o) => session::dispatch(&o),
        Commands::External(words) => external(&words, global),
    }
}

/// A command a backend or a plugin of the project adds.
#[cfg(feature = "wasm-backends")]
fn external(words: &[OsString], global: &GlobalArguments) -> ExitCode {
    commands::contributed::run(words, global)
}

#[cfg(not(feature = "wasm-backends"))]
fn external(words: &[OsString], global: &GlobalArguments) -> ExitCode {
    let name = (words.first()).map(|w| w.to_string_lossy().into_owned());
    let diagnostic = Diagnostic::new(
        codes::P052,
        Severity::Error,
        format!(
            "flick has no command `{}`: this build adds no contributed commands",
            name.unwrap_or_default()
        ),
    );
    let outcome = Outcome {
        sources: SourceMap::default(),
        diagnostics: vec![diagnostic],
    };
    report(outcome, global)
}
