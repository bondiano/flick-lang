//! Bounded local compiler session server (`#2553`).
//!
//! Keeps built-in interfaces, compiled backend component images (`runtimes`),
//! and an LRU-bounded map of per-project disk `ModuleCache`s warm in memory.
//! Unsaved editor overlays always execute on an isolated `FsHost::with_edits`
//! without mutating or reading the shared disk cache.

use std::path::Path;
use std::process::ExitCode;

#[cfg(not(unix))]
pub(crate) fn serve(_socket: &Path, _idle_secs: u64, _max_projects: usize) -> ExitCode {
    eprintln!("flick session serve: local compiler sessions require Unix domain sockets");
    ExitCode::FAILURE
}

#[cfg(unix)]
pub(crate) fn serve(socket: &Path, idle_secs: u64, max_projects: usize) -> ExitCode {
    unix_server::serve(socket, idle_secs, max_projects)
}

#[cfg(unix)]
mod unix_server {
    use std::cell::RefCell;
    use std::collections::{BTreeMap, HashMap};
    use std::env;
    use std::ffi::OsString;
    use std::fs;
    use std::io::{self, BufRead, BufReader, Write};
    use std::os::unix::fs::PermissionsExt;
    use std::os::unix::net::{UnixListener, UnixStream};
    use std::path::{Path, PathBuf};
    use std::process::{self, ExitCode};
    use std::rc::Rc;
    use std::thread;
    use std::time::{Duration, Instant};

    use flick_core::project::{self, ModuleCache};

    use super::super::{SessionRequest, SessionResponse, SessionStatus, capture_isolation_env};
    use crate::args::{CommandArguments, Commands, DiagnosticsFormat};
    use crate::backends::options::{ParseOutcome, parse_cli};
    use crate::command::Command;
    use crate::commands::{BuildCommand, CheckCommand};
    use crate::sources::FsHost;
    #[cfg(feature = "vm")]
    use crate::vm;
    use crate::{backends, builtins, package_cache, plugins, report, stdlib, timings, toolchain};

    struct CachedProject {
        last_used: Instant,
        had_disk_cache: bool,
        modules: Rc<RefCell<ModuleCache>>,
    }

    struct SessionState {
        fingerprint: String,
        env: BTreeMap<String, String>,
        started: Instant,
        last_activity: Instant,
        idle_limit: Duration,
        max_projects: usize,
        requests_served: u64,
        projects: HashMap<PathBuf, CachedProject>,
    }

    impl SessionState {
        fn project_cache(&mut self, root: &Path) -> Rc<RefCell<ModuleCache>> {
            let key = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
            let disk_cache_present = key.join(".flick").join("cache").exists();
            let now = Instant::now();
            if let Some(entry) = self.projects.get_mut(&key) {
                entry.last_used = now;
                // If `.flick/cache` was deleted externally (e.g. clean rebuild / `warm-deps`),
                // reset the in-memory `ModuleCache` so clean builds genuinely recompile.
                if entry.had_disk_cache && !disk_cache_present {
                    *entry.modules.borrow_mut() = ModuleCache::default();
                    entry.had_disk_cache = false;
                } else {
                    entry.had_disk_cache |= disk_cache_present;
                }
                return Rc::clone(&entry.modules);
            }
            let cap = self.max_projects.max(1);
            while self.projects.len() >= cap {
                let oldest = self
                    .projects
                    .iter()
                    .min_by_key(|(_, v)| v.last_used)
                    .map(|(k, _)| k.clone());
                let Some(evict) = oldest else {
                    break;
                };
                self.projects.remove(&evict);
            }
            let modules = Rc::new(RefCell::new(ModuleCache::default()));
            self.projects.insert(
                key,
                CachedProject {
                    last_used: now,
                    had_disk_cache: disk_cache_present,
                    modules: Rc::clone(&modules),
                },
            );
            modules
        }

        fn note_disk_cache(&mut self, root: &Path) {
            let key = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
            if let Some(entry) = self.projects.get_mut(&key)
                && key.join(".flick").join("cache").exists()
            {
                entry.had_disk_cache = true;
            }
        }
    }

    pub(super) fn serve(socket: &Path, idle_secs: u64, max_projects: usize) -> ExitCode {
        let Some(fingerprint) = toolchain::fingerprint() else {
            eprintln!("flick session serve: cannot determine toolchain fingerprint");
            return ExitCode::FAILURE;
        };
        if let Some(parent) = socket.parent()
            && !parent.as_os_str().is_empty()
            && let Err(e) = fs::create_dir_all(parent)
        {
            eprintln!("flick session serve: cannot create socket dir: {e}");
            return ExitCode::FAILURE;
        }
        if socket.exists() {
            if UnixStream::connect(socket).is_ok() {
                eprintln!(
                    "flick session serve: another session is already listening on {}",
                    socket.display()
                );
                return ExitCode::FAILURE;
            }
            let _ = fs::remove_file(socket);
        }
        let listener = match UnixListener::bind(socket) {
            Ok(listener) => listener,
            Err(e) => {
                eprintln!("flick session serve: cannot bind {}: {e}", socket.display());
                return ExitCode::FAILURE;
            }
        };
        let _ = fs::set_permissions(socket, fs::Permissions::from_mode(0o600));
        let _ = listener.set_nonblocking(true);

        // Pre-warm stdlib and built-in interfaces once for the entire session.
        builtins::keep_modules();
        let _ = stdlib::prepare(None);
        let _ = builtins::prepare_in(false);

        let mut state = SessionState {
            fingerprint,
            env: capture_isolation_env(),
            started: Instant::now(),
            last_activity: Instant::now(),
            idle_limit: Duration::from_secs(idle_secs.max(1)),
            max_projects: max_projects.max(1),
            requests_served: 0,
            projects: HashMap::new(),
        };

        let mut stop_requested = false;
        while !stop_requested {
            match listener.accept() {
                Ok((stream, _)) => {
                    let _ = stream.set_nonblocking(false);
                    state.last_activity = Instant::now();
                    if handle_connection(stream, &mut state) {
                        stop_requested = true;
                    }
                }
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => {
                    if state.last_activity.elapsed() >= state.idle_limit {
                        break;
                    }
                    thread::sleep(Duration::from_millis(5));
                }
                Err(_) => break,
            }
        }
        let _ = fs::remove_file(socket);
        ExitCode::SUCCESS
    }

    fn handle_connection(mut stream: UnixStream, state: &mut SessionState) -> bool {
        let mut reader = BufReader::new(match stream.try_clone() {
            Ok(s) => s,
            Err(_) => return false,
        });
        let mut line = String::new();
        let Ok(n) = reader.read_line(&mut line) else {
            return false;
        };
        if n == 0 {
            return false;
        }
        let req: SessionRequest = match serde_json::from_str(&line) {
            Ok(req) => req,
            Err(e) => {
                let _ = write_response(
                    &mut stream,
                    &SessionResponse::Incompatible {
                        reason: format!("malformed session request: {e}"),
                    },
                );
                return false;
            }
        };
        let (response, stop) = match req {
            SessionRequest::Status { fingerprint } => {
                if fingerprint == state.fingerprint {
                    (
                        SessionResponse::Status(SessionStatus {
                            pid: process::id(),
                            fingerprint: state.fingerprint.clone(),
                            requests_served: state.requests_served,
                            cached_projects: state.projects.len(),
                            max_projects: state.max_projects,
                            idle_secs: state.idle_limit.as_secs(),
                            uptime_ms: u64::try_from(state.started.elapsed().as_millis())
                                .unwrap_or(u64::MAX),
                        }),
                        false,
                    )
                } else {
                    (
                        SessionResponse::Incompatible {
                            reason: "compiler fingerprint mismatch".to_owned(),
                        },
                        false,
                    )
                }
            }
            SessionRequest::Stop { fingerprint } => {
                if fingerprint == state.fingerprint {
                    (SessionResponse::Stopped, true)
                } else {
                    (
                        SessionResponse::Incompatible {
                            reason: "compiler fingerprint mismatch".to_owned(),
                        },
                        false,
                    )
                }
            }
            SessionRequest::Run {
                fingerprint,
                cwd,
                argv,
                env,
                overlays,
            } => {
                if fingerprint != state.fingerprint {
                    (
                        SessionResponse::Incompatible {
                            reason: "compiler fingerprint mismatch".to_owned(),
                        },
                        false,
                    )
                } else if env != state.env {
                    (
                        SessionResponse::Incompatible {
                            reason: "client environment differs from session isolation scope"
                                .to_owned(),
                        },
                        false,
                    )
                } else {
                    state.requests_served += 1;
                    (execute_run(&cwd, &argv, &overlays, state), false)
                }
            }
        };
        let _ = write_response(&mut stream, &response);
        stop
    }

    fn write_response(stream: &mut UnixStream, response: &SessionResponse) -> io::Result<()> {
        let mut payload = serde_json::to_string(response).unwrap_or_else(|_| "{}".to_owned());
        payload.push('\n');
        stream.write_all(payload.as_bytes())?;
        stream.flush()
    }

    fn execute_run(
        cwd: &Path,
        argv: &[String],
        overlays: &BTreeMap<PathBuf, String>,
        state: &mut SessionState,
    ) -> SessionResponse {
        // Temporarily switch cwd only for project discovery / option parsing.
        let prev_cwd = env::current_dir().ok();
        if env::set_current_dir(cwd).is_err() {
            return SessionResponse::Incompatible {
                reason: format!("cannot enter working directory {}", cwd.display()),
            };
        }
        let raw: Vec<OsString> = argv.iter().map(OsString::from).collect();
        let parsed = parse_cli(&raw, None);
        let result = match parsed {
            ParseOutcome::Exit(_) => SessionResponse::Incompatible {
                reason: "CLI parsing exited early; handle standalone".to_owned(),
            },
            ParseOutcome::Parsed(parsed_cmd) => run_parsed(*parsed_cmd, cwd, overlays, state),
        };
        if let Some(prev) = prev_cwd {
            let _ = env::set_current_dir(prev);
        }
        result
    }

    fn run_parsed(
        args: CommandArguments,
        cwd: &Path,
        overlays: &BTreeMap<PathBuf, String>,
        state: &mut SessionState,
    ) -> SessionResponse {
        let global = &args.global;
        package_cache::configure_replica(global.offline);
        #[cfg(feature = "vm")]
        vm::configure_remote_store(global.offline);
        plugins::set_offline(global.offline || env::var_os("CI").is_some());
        backends::allow_tools(global.allow_tool.clone());
        backends::set_offline(global.offline);
        let _ = stdlib::prepare(global.project.as_deref());

        let project_root = global.project.as_deref().map_or_else(
            || cwd.to_path_buf(),
            |p| {
                let path = Path::new(p);
                let full = if path.is_absolute() {
                    path.to_path_buf()
                } else {
                    cwd.join(path)
                };
                if full.is_file() {
                    full.parent().unwrap_or(cwd).to_path_buf()
                } else {
                    full
                }
            },
        );

        let has_overlays = !overlays.is_empty();
        let mut host = FsHost::snapshot_in(cwd.to_path_buf());
        if has_overlays {
            let edits: HashMap<PathBuf, String> = overlays
                .iter()
                .map(|(k, v)| {
                    let full = if k.is_absolute() {
                        k.clone()
                    } else {
                        cwd.join(k)
                    };
                    (project::normalize(&full), v.clone())
                })
                .collect();
            host = host.with_edits(edits);
        }

        timings::begin_session_request(global.timings);
        let started = Instant::now();
        let (mut outcome, summary) = match args.cmd {
            Commands::Build(options) if !options.watch && !has_overlays => {
                let cache = state.project_cache(&project_root);
                let cmd =
                    BuildCommand::new(options, global.project.clone(), None).with_modules(cache);
                let outcome = cmd.run_in(&host);
                state.note_disk_cache(&project_root);
                let summary = (matches!(global.diagnostics, DiagnosticsFormat::Human)
                    && !global.quiet)
                    .then(|| cmd.summary(&outcome, started.elapsed(), false))
                    .flatten();
                (outcome, summary)
            }
            Commands::Check(options) if !options.watch && !options.fix => {
                let cache = (!has_overlays).then(|| state.project_cache(&project_root));
                let cmd = CheckCommand::new(options, global.project.clone());
                let outcome = cmd.run_in(&host, cache.as_ref());
                (outcome, None)
            }
            _ => {
                timings::begin_session_request(false);
                return SessionResponse::Incompatible {
                    reason: "command runs standalone outside session".to_owned(),
                };
            }
        };

        if global.warnings_as_errors {
            outcome.diagnostics = report::promote(&outcome.diagnostics);
        }
        let exit_code = report::code(&outcome.diagnostics);
        let mut stderr = report::format_diagnostics(global, &outcome.sources, &outcome.diagnostics);
        if let Some(summary) = summary {
            stderr.push_str(&summary);
        }
        if let Some(timing_text) =
            timings::take_formatted(global, timings::Status::of(exit_code == 0))
        {
            stderr.push_str(&timing_text);
        }
        timings::begin_session_request(false);

        SessionResponse::Completed {
            exit_code,
            stdout: String::new(),
            stderr,
            served_by_session: true,
        }
    }
}
