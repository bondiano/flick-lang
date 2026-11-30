//! Stdio protocol runner for the `test/literal` fixture backend (`live` & `replay`).

use std::collections::BTreeMap;
use std::fs;
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, mpsc};
use std::thread;
use std::time::Instant;

use flick_backend::session::protocol::{
    EvalResult, HostMessage, PROTOCOL_VERSION, ProtocolError, RunnerMessage, read_frame,
    write_frame,
};
use flick_ir::Program;

use super::SessionArtifact;
use super::eval::SessionState;

/// Configuration for the literal fixture stdio session runner.
#[derive(Debug, Clone)]
pub struct RunnerConfig {
    pub mode: String,
    pub protocol_version: u32,
    pub ignore_interrupt: bool,
    pub work_dir: PathBuf,
}

impl Default for RunnerConfig {
    fn default() -> Self {
        Self {
            mode: "live".to_owned(),
            protocol_version: PROTOCOL_VERSION,
            ignore_interrupt: false,
            work_dir: PathBuf::from("."),
        }
    }
}

/// Runs the framed CBOR protocol loop on process stdin/stdout.
pub fn run_stdio(config: &RunnerConfig) -> Result<(), String> {
    let stdin = io::stdin();
    let stdout = io::stdout();
    serve(stdin, stdout, config)
}

/// Serves the framed CBOR protocol over arbitrary `(reader, writer)` streams.
#[allow(clippy::too_many_lines)]
pub fn serve<R: Read + Send + 'static, W: Write>(
    mut reader: R,
    mut writer: W,
    config: &RunnerConfig,
) -> Result<(), String> {
    let interrupt = Arc::new(AtomicBool::new(false));
    let reader_interrupt = Arc::clone(&interrupt);
    let (tx, rx) = mpsc::channel::<Result<HostMessage, ProtocolError>>();
    let reader_handle = thread::spawn(move || {
        loop {
            match read_frame::<_, HostMessage>(&mut reader) {
                Ok(HostMessage::Interrupt { .. }) => {
                    reader_interrupt.store(true, Ordering::Release);
                }
                Ok(msg) => {
                    let is_shutdown = matches!(msg, HostMessage::Shutdown);
                    if tx.send(Ok(msg)).is_err() || is_shutdown {
                        break;
                    }
                }
                Err(ProtocolError::Eof) => {
                    let _ = tx.send(Err(ProtocolError::Eof));
                    break;
                }
                Err(err) => {
                    let _ = tx.send(Err(err));
                    break;
                }
            }
        }
    });

    let mut state = SessionState::default();
    let mut loaded: BTreeMap<u32, SessionArtifact> = BTreeMap::new();
    let mut mode = config.mode.clone();

    while let Ok(frame) = rx.recv() {
        let msg = match frame {
            Ok(msg) => msg,
            Err(ProtocolError::Eof) => break,
            Err(err) => {
                let _ = write_frame(
                    &mut writer,
                    &RunnerMessage::Error {
                        message: err.to_string(),
                    },
                );
                break;
            }
        };

        match msg {
            HostMessage::Hello {
                mode: host_mode, ..
            } => {
                if !host_mode.is_empty() {
                    mode = host_mode;
                }
                write_frame(
                    &mut writer,
                    &RunnerMessage::Ready {
                        protocol_version: config.protocol_version,
                    },
                )
                .map_err(|e| e.to_string())?;
            }
            HostMessage::Load {
                phrase_id, path, ..
            } => {
                let full_path = resolve_artifact_path(&config.work_dir, &path);
                match load_artifact(&full_path) {
                    Ok(artifact) => {
                        loaded.insert(phrase_id, artifact);
                        write_frame(&mut writer, &RunnerMessage::Loaded { phrase_id })
                            .map_err(|e| e.to_string())?;
                    }
                    Err(message) => {
                        write_frame(&mut writer, &RunnerMessage::Error { message })
                            .map_err(|e| e.to_string())?;
                    }
                }
            }
            HostMessage::Eval {
                phrase_id,
                module,
                entry,
                is_task,
                expected_type,
                ..
            } => {
                interrupt.store(false, Ordering::Release);
                let start = Instant::now();
                let Some(artifact) = loaded.get(&phrase_id) else {
                    write_frame(
                        &mut writer,
                        &RunnerMessage::Error {
                            message: format!("phrase {phrase_id} was not loaded before eval"),
                        },
                    )
                    .map_err(|e| e.to_string())?;
                    continue;
                };
                let program = match Program::from_cbor(&artifact.program_cbor) {
                    Ok(p) => p,
                    Err(e) => {
                        write_frame(
                            &mut writer,
                            &RunnerMessage::Result {
                                phrase_id,
                                outcome: EvalResult::Fault {
                                    message: format!("invalid IR in artifact: {e}"),
                                },
                                stdout: String::new(),
                                stderr: String::new(),
                                elapsed_ms: elapsed_ms(start),
                                build_ms: None,
                                run_ms: None,
                            },
                        )
                        .map_err(|err| err.to_string())?;
                        continue;
                    }
                };
                let effective_mode = if artifact.mode.is_empty() {
                    mode.as_str()
                } else {
                    artifact.mode.as_str()
                };
                let build_elapsed = elapsed_ms(start);
                let run_start = Instant::now();
                let eval_out = if effective_mode == "replay" {
                    SessionState::eval_replay(
                        &program.modules,
                        &module,
                        entry.as_deref(),
                        is_task,
                        expected_type.as_ref(),
                        &interrupt,
                        config.ignore_interrupt,
                    )
                } else if let Some(target) = program.modules.iter().find(|m| m.name == module) {
                    state.eval_live(
                        target,
                        entry.as_deref(),
                        is_task,
                        expected_type.as_ref(),
                        &interrupt,
                        config.ignore_interrupt,
                    )
                } else {
                    write_frame(
                        &mut writer,
                        &RunnerMessage::Result {
                            phrase_id,
                            outcome: EvalResult::Fault {
                                message: format!("module `{module}` not found in loaded chunk"),
                            },
                            stdout: String::new(),
                            stderr: String::new(),
                            elapsed_ms: elapsed_ms(start),
                            build_ms: None,
                            run_ms: None,
                        },
                    )
                    .map_err(|e| e.to_string())?;
                    continue;
                };

                let response = if eval_out.interrupted {
                    RunnerMessage::Interrupted {
                        phrase_id: Some(phrase_id),
                        finalized: eval_out.finalized,
                        stdout: eval_out.stdout,
                        stderr: String::new(),
                        elapsed_ms: elapsed_ms(start),
                    }
                } else {
                    let is_replay = effective_mode == "replay";
                    RunnerMessage::Result {
                        phrase_id,
                        outcome: eval_out.outcome,
                        stdout: eval_out.stdout,
                        stderr: String::new(),
                        elapsed_ms: elapsed_ms(start),
                        build_ms: is_replay.then_some(build_elapsed),
                        run_ms: is_replay.then_some(elapsed_ms(run_start)),
                    }
                };
                write_frame(&mut writer, &response).map_err(|e| e.to_string())?;
            }
            HostMessage::Ping { seq } => {
                write_frame(&mut writer, &RunnerMessage::Pong { seq })
                    .map_err(|e| e.to_string())?;
            }
            HostMessage::Interrupt { .. } => {
                interrupt.store(true, Ordering::Release);
            }
            HostMessage::Shutdown => break,
        }
    }

    let _ = reader_handle.join();
    Ok(())
}

fn resolve_artifact_path(work_dir: &Path, path: &str) -> PathBuf {
    let p = Path::new(path);
    if p.is_absolute() {
        p.to_path_buf()
    } else {
        work_dir.join(p)
    }
}

fn load_artifact(path: &Path) -> Result<SessionArtifact, String> {
    let bytes =
        fs::read(path).map_err(|e| format!("cannot read artifact `{}`: {e}", path.display()))?;
    ciborium::from_reader(bytes.as_slice())
        .map_err(|e| format!("cannot decode artifact `{}`: {e}", path.display()))
}

fn elapsed_ms(start: Instant) -> u64 {
    u64::try_from(start.elapsed().as_millis()).unwrap_or(u64::MAX)
}
