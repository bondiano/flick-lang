//! Bounded REPL value/stdout output, spill-to-temp-file buffer (`:output`),
//! live terminal width probing, and VM `List.Core.range` intrinsic acceleration.

use std::fs::{self, File};
use std::io::{self, IsTerminal as _, Write};
#[cfg(test)]
use std::path::Path;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::{env, process};

#[cfg(feature = "vm")]
use flick_core::ir::memory::{
    Block, CodeId, Exit, Function, Instruction, Intrinsic, Name as MemoryName, Operation, Program,
    ValueRep,
};
#[cfg(feature = "vm")]
use flick_core::repl::Session;
use flick_core::repl::{PrintOptions, PrintableValue, format_value};
use flick_core::types::Type;
#[cfg(feature = "vm")]
use flick_vm::session::EvalOutcome;
#[cfg(unix)]
use rustix::termios;

#[cfg(feature = "vm")]
use super::engine::EngineResponse;

/// Default maximum formatted byte length for one printed REPL value (64 KiB).
pub const DEFAULT_MAX_VALUE_BYTES: usize = 64 * 1024;

/// Maximum stdout lines printed directly per phrase before spilling to a temp file.
pub const MAX_STDOUT_LINES: usize = 10_000;

const TEST_PANIC_ENV: &str = "FLICK_REPL_TEST_PANIC_PRINTER";

static SPILL_COUNTER: AtomicU64 = AtomicU64::new(0);
static TEST_PANIC_ARMED: AtomicBool = AtomicBool::new(true);

/// Formats `value` with `options`, enforcing `max_bytes` total output size.
///
/// Honors the test-only `FLICK_REPL_TEST_PANIC_PRINTER` hook (`1` triggers once;
/// `always` triggers on every formatted value) so panic recovery can be tested
/// end-to-end through the real CLI binary.
pub fn format_repl_value(
    value: &PrintableValue,
    ty: Option<&Type>,
    options: &PrintOptions,
    max_bytes: usize,
) -> String {
    maybe_trigger_test_printer_panic();
    let rendered = format_value(value, ty, options);
    truncate_value_output(&rendered, max_bytes, options.color)
}

fn maybe_trigger_test_printer_panic() {
    let Ok(mode) = env::var(TEST_PANIC_ENV) else {
        return;
    };
    let should_panic = match mode.trim() {
        "1" | "once" => TEST_PANIC_ARMED.swap(false, Ordering::AcqRel),
        "always" => true,
        _ => false,
    };
    assert!(!should_panic, "simulated REPL printer panic");
}

/// Truncates `rendered` to at most `max_bytes` UTF-8 bytes, appending a clear
/// ellipsis notice (and ANSI reset when `color` is active) if truncated.
pub fn truncate_value_output(rendered: &str, max_bytes: usize, color: bool) -> String {
    if max_bytes == 0 || rendered.len() <= max_bytes {
        return rendered.to_owned();
    }
    let mut cut = max_bytes;
    while cut > 0 && !rendered.is_char_boundary(cut) {
        cut -= 1;
    }
    let omitted = rendered.len() - cut;
    let reset = if color { "\x1b[0m" } else { "" };
    format!(
        "{}{reset}\n… (truncated at {max_bytes} bytes; {omitted} more bytes)",
        &rendered[..cut]
    )
}

/// Queries the live terminal width in columns when stdout is a TTY, falling
/// back to `$COLUMNS` or 80 columns.
pub fn current_terminal_width() -> usize {
    #[cfg(unix)]
    if io::stdout().is_terminal()
        && let Ok(size) = termios::tcgetwinsize(io::stdout())
        && size.ws_col > 0
    {
        return usize::from(size.ws_col).clamp(20, 400);
    }
    env::var("COLUMNS")
        .ok()
        .and_then(|v| v.parse::<usize>().ok())
        .map_or(80, |w| w.clamp(20, 400))
}

/// Manages bounded phrase stdout streaming and temporary spill files for `:output`.
///
/// All spill files created during a session are deleted automatically on [`Drop`].
#[derive(Debug, Default)]
pub struct OutputBuffer {
    last_spill: Option<PathBuf>,
    temp_files: Vec<PathBuf>,
}

impl OutputBuffer {
    /// Creates a new empty output buffer.
    pub fn new() -> Self {
        Self::default()
    }

    /// Writes `captured` stdout to `out`, capping inline output at
    /// [`MAX_STDOUT_LINES`] and spilling the full text to a temp file when exceeded.
    pub fn write_stdout<W: Write>(&mut self, captured: &str, out: &mut W) -> io::Result<()> {
        if captured.is_empty() {
            return Ok(());
        }
        self.write_stdout_with_limit(captured, MAX_STDOUT_LINES, out)
    }

    /// Like [`Self::write_stdout`] with an explicit `line_limit` (for tests).
    pub fn write_stdout_with_limit<W: Write>(
        &mut self,
        captured: &str,
        line_limit: usize,
        out: &mut W,
    ) -> io::Result<()> {
        if captured.is_empty() {
            return Ok(());
        }
        let total_lines = count_lines(captured);
        if total_lines <= line_limit {
            out.write_all(captured.as_bytes())?;
            if !captured.ends_with('\n') {
                out.write_all(b"\n")?;
            }
            out.flush()?;
            return Ok(());
        }

        let spill_path = self.spill_to_temp_file(captured)?;
        self.last_spill = Some(spill_path);

        let prefix_end: usize = captured
            .split_inclusive('\n')
            .take(line_limit)
            .map(str::len)
            .sum();
        let head = &captured[..prefix_end];
        out.write_all(head.as_bytes())?;
        if !head.ends_with('\n') {
            out.write_all(b"\n")?;
        }
        let remaining = total_lines.saturating_sub(line_limit);
        writeln!(out, "… {remaining} more lines (see :output)")?;
        out.flush()
    }

    /// Streams the full spilled stdout from the most recent truncated phrase.
    pub fn show_last<WOut: Write, WErr: Write>(
        &self,
        stdout: &mut WOut,
        stderr: &mut WErr,
    ) -> io::Result<()> {
        let Some(path) = &self.last_spill else {
            writeln!(stderr, "(no buffered output)")?;
            stderr.flush()?;
            return Ok(());
        };
        let mut file = File::open(path)?;
        let copied = io::copy(&mut file, stdout)?;
        if copied > 0 {
            let ends_nl = fs::read(path).is_ok_and(|b| b.ends_with(b"\n"));
            if !ends_nl {
                stdout.write_all(b"\n")?;
            }
        }
        stdout.flush()
    }

    /// Path of the most recent spill file, if any (for tests).
    #[cfg(test)]
    pub fn last_spill_path(&self) -> Option<&Path> {
        self.last_spill.as_deref()
    }

    fn spill_to_temp_file(&mut self, content: &str) -> io::Result<PathBuf> {
        let id = SPILL_COUNTER.fetch_add(1, Ordering::Relaxed);
        let path = env::temp_dir().join(format!("flick-repl-output-{}-{id}.txt", process::id()));
        fs::write(&path, content.as_bytes())?;
        self.temp_files.push(path.clone());
        Ok(path)
    }
}

impl Drop for OutputBuffer {
    fn drop(&mut self) {
        for path in self.temp_files.drain(..) {
            let _ = fs::remove_file(path);
        }
    }
}

fn count_lines(text: &str) -> usize {
    if text.is_empty() {
        return 0;
    }
    text.split_inclusive('\n').count()
}

/// Rewrites stdlib `List.Core.range` in a lowered REPL VM program to use
/// `Intrinsic::ListRange` directly, avoiding millions of Reference closure calls
/// on large ranges such as `List.range 0 10000000`.
#[cfg(feature = "vm")]
pub(super) fn accelerate_list_range(program: &mut Program) {
    let target = MemoryName::new("List.Core", "range");
    let Some(init_id) = program
        .globals
        .iter()
        .find(|g| g.name == target)
        .map(|g| g.initializer)
    else {
        return;
    };
    let next_id: CodeId = program
        .functions
        .keys()
        .next_back()
        .copied()
        .map_or(0, |id| id + 1);
    let outer_id = next_id;
    let inner_id = next_id + 1;

    // Inner closure: `(env, until) -> Intrinsic::ListRange(env[0], until)`
    let inner = Function {
        params: vec![0, 1],
        body: Block {
            instructions: vec![
                Instruction::Let {
                    binding: 2,
                    value: Operation::Project {
                        object: 0,
                        field: 0,
                        rep: ValueRep::Cell,
                    },
                },
                Instruction::Let {
                    binding: 3,
                    value: Operation::Intrinsic {
                        kind: Intrinsic::ListRange,
                        args: vec![2, 1],
                    },
                },
                Instruction::Drop(0),
            ],
            exit: Exit::Return(3),
        },
    };
    // Outer closure: `(env, start) -> Closure(inner, [start])`
    let outer = Function {
        params: vec![0, 1],
        body: Block {
            instructions: vec![
                Instruction::Drop(0),
                Instruction::Let {
                    binding: 2,
                    value: Operation::Closure {
                        code: inner_id,
                        captures: vec![1],
                    },
                },
            ],
            exit: Exit::Return(2),
        },
    };
    // Global initializer: `() -> Closure(outer, [])`
    let init = Function {
        params: Vec::new(),
        body: Block {
            instructions: vec![Instruction::Let {
                binding: 0,
                value: Operation::Closure {
                    code: outer_id,
                    captures: Vec::new(),
                },
            }],
            exit: Exit::Return(0),
        },
    };
    program.functions.insert(inner_id, inner);
    program.functions.insert(outer_id, outer);
    program.functions.insert(init_id, init);
}

/// Maps a VM [`EvalOutcome`] into a backend-neutral [`EngineResponse`].
/// Formats an unhandled effect or service error message with the matching REPL
/// recovery hint (`:provide` for services, `:handle` for effects).
pub(super) fn format_unhandled_capability(
    effect: &str,
    op: &str,
    is_service: bool,
) -> (String, String) {
    let short = effect.rsplit('.').next().unwrap_or(effect).to_owned();
    let hint = if is_service {
        format!(
            "unhandled service `{short}` (operation `{op}`); \
             provide a layer with `:provide <layer expr>`"
        )
    } else {
        format!(
            "unhandled effect `{short}` (operation `{op}`); \
             install a handler with `:handle <expr>`"
        )
    };
    (short, hint)
}

#[cfg(feature = "vm")]
pub(super) fn map_vm_outcome(outcome: EvalOutcome, session: &Session) -> EngineResponse {
    match outcome {
        EvalOutcome::Value { rendered, stdout } => EngineResponse::Output {
            stdout,
            result: Some(rendered),
        },
        EvalOutcome::Declaration { stdout } => EngineResponse::Output {
            stdout,
            result: None,
        },
        EvalOutcome::TypedError { rendered, stdout } => EngineResponse::TypedError {
            stdout,
            message: rendered,
        },
        EvalOutcome::UnhandledEffect { effect, op, stdout } => {
            let (short, hint) =
                format_unhandled_capability(&effect, &op, session.is_service(&effect));
            EngineResponse::UnhandledEffect {
                stdout,
                effect: short,
                hint,
            }
        }
        EvalOutcome::Interrupted { stdout } => EngineResponse::Interrupted { stdout },
        EvalOutcome::CapabilityDenied {
            capability,
            binding,
            span,
            stdout,
        } => {
            let loc = span.map_or_else(String::new, |s| {
                format!(" (file {}, bytes {}..{})", s.file, s.start, s.end)
            });
            EngineResponse::Error {
                stdout,
                message: format!("capability `{capability}` denied for `{binding}`{loc}"),
            }
        }
        EvalOutcome::LimitExceeded {
            message, stdout, ..
        } => EngineResponse::Error { stdout, message },
        EvalOutcome::Fault { message, stdout } => EngineResponse::Error {
            stdout,
            message: format!("runtime error: {message}"),
        },
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;
    use std::fmt::Write as _;

    use flick_core::ir::memory::{Block, Exit, Function, Global, Name, Program, validate};

    use super::{OutputBuffer, accelerate_list_range, truncate_value_output};

    #[test]
    fn value_byte_cap_truncates_utf8_safely_and_resets_ansi() {
        let short = truncate_value_output("42 : Int", 64, false);
        assert_eq!(short, "42 : Int");

        let unicode = "é".repeat(100);
        let cut = truncate_value_output(&unicode, 15, true);
        assert!(cut.contains("\x1b[0m"));
        assert!(cut.contains("truncated at 15 bytes"));
    }

    #[test]
    fn stdout_spill_caps_lines_retrieves_via_output_and_cleans_up_on_drop() {
        let mut big = String::new();
        for i in 0..120 {
            let _ = writeln!(big, "line-{i}");
        }

        let spill_path = {
            let mut buf = OutputBuffer::new();
            let mut out = Vec::new();
            buf.write_stdout_with_limit(&big, 10, &mut out)
                .expect("write bounded stdout");
            let shown = String::from_utf8(out).expect("utf8");
            assert_eq!(shown.lines().count(), 11);
            assert!(shown.contains("line-0"));
            assert!(shown.contains("line-9"));
            assert!(!shown.contains("line-10\n"));
            assert!(shown.contains("… 110 more lines (see :output)"));

            let mut full = Vec::new();
            let mut err = Vec::new();
            buf.show_last(&mut full, &mut err).expect("show_last");
            assert!(err.is_empty());
            assert_eq!(String::from_utf8(full).expect("utf8"), big);

            let path = buf.last_spill_path().expect("spill file").to_path_buf();
            assert!(path.exists(), "spill file should exist while alive");
            path
        };

        assert!(
            !spill_path.exists(),
            "spill temp file should be cleaned up on session drop"
        );
    }

    #[test]
    fn accelerate_list_range_produces_valid_counted_memory_ir() {
        let mut program = Program {
            functions: BTreeMap::from([(
                0,
                Function {
                    params: Vec::new(),
                    body: Block {
                        instructions: Vec::new(),
                        exit: Exit::Return(0),
                    },
                },
            )]),
            globals: vec![Global {
                name: Name::new("List.Core", "range"),
                initializer: 0,
            }],
            op_spans: BTreeMap::new(),
            ..Default::default()
        };
        accelerate_list_range(&mut program);
        for func in program.functions.values() {
            validate(func).expect("accelerated List.Core.range must pass Perceus IR validation");
        }
    }
}
