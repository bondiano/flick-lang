//! Delayed stderr spinner for slow interactive REPL evaluations and commands.
//!
//! Fast evaluations finish before [`DELAY`] elapses and never touch stderr.
//! Longer work shows a single-line braille spinner with elapsed time, then
//! erases the line cleanly before any output or diagnostic prints.

use std::env;
use std::ffi::OsStr;
use std::fmt::Write as _;
use std::io::{self, IsTerminal as _, Write};
use std::iter::repeat_n;
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, SyncSender};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

#[cfg(unix)]
use rustix::termios::tcgetwinsize;

use super::DispatchState;
use crate::args::DiagnosticsFormat;

const FRAMES: [char; 10] = ['⠋', '⠙', '⠹', '⠸', '⠼', '⠴', '⠦', '⠧', '⠇', '⠏'];
/// Delay before showing the spinner so fast phrases stay instant and flicker-free.
const DELAY: Duration = Duration::from_millis(150);
const INTERVAL: Duration = Duration::from_millis(80);
const VIOLET_BOLD: &str = "\x1b[1;38;2;183;165;255m";
const DIM: &str = "\x1b[2m";
const RESET: &str = "\x1b[0m";

/// Whether a slow REPL action should show a live delayed spinner on stderr.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum WaitSpinner {
    Off,
    On,
}

impl WaitSpinner {
    pub(super) fn for_repl(state: &DispatchState, terminal_origin: bool) -> Self {
        if terminal_origin
            && state.is_interactive()
            && state.color
            && state.diagnostics == DiagnosticsFormat::Human
            && io::stderr().is_terminal()
            && env::var_os("TERM").as_deref() != Some(OsStr::new("dumb"))
            && env::var_os("CI").is_none()
        {
            Self::On
        } else {
            Self::Off
        }
    }
}

/// Runs `work`, showing a delayed spinner with `label` on stderr when `mode` is [`WaitSpinner::On`].
///
/// The spinner line is guaranteed to be erased and its thread joined before this
/// function returns (including on unwind).
pub(super) fn with_spinner<T>(
    mode: WaitSpinner,
    label: &'static str,
    work: impl FnOnce() -> T,
) -> T {
    let _guard = Spinner::start(mode, label);
    work()
}

struct Spinner {
    stop: Option<SyncSender<()>>,
    worker: Option<JoinHandle<()>>,
}

impl Spinner {
    fn start(mode: WaitSpinner, label: &'static str) -> Self {
        if mode == WaitSpinner::Off {
            return Self {
                stop: None,
                worker: None,
            };
        }
        let started = Instant::now();
        let (tx, rx) = mpsc::sync_channel(1);
        let worker = thread::Builder::new()
            .name("flick-repl-spinner".to_owned())
            .spawn(move || {
                let mut sink = StderrSink;
                run_loop(&rx, label, started, DELAY, INTERVAL, &mut sink);
            })
            .ok();
        let stop = worker.is_some().then_some(tx);
        Self { stop, worker }
    }
}

impl Drop for Spinner {
    fn drop(&mut self) {
        if let Some(stop) = self.stop.take() {
            let _ = stop.try_send(());
        }
        if let Some(worker) = self.worker.take() {
            let _ = worker.join();
        }
    }
}

trait SpinnerSink {
    fn columns(&self) -> usize;
    fn write_bytes(&mut self, bytes: &[u8]) -> bool;
}

struct StderrSink;

impl SpinnerSink for StderrSink {
    fn columns(&self) -> usize {
        stderr_columns()
    }

    fn write_bytes(&mut self, bytes: &[u8]) -> bool {
        let mut stderr = io::stderr().lock();
        stderr
            .write_all(bytes)
            .and_then(|()| stderr.flush())
            .is_ok()
    }
}

fn run_loop(
    stop: &Receiver<()>,
    label: &str,
    started: Instant,
    delay: Duration,
    interval: Duration,
    sink: &mut impl SpinnerSink,
) {
    match stop.recv_timeout(delay) {
        Ok(()) | Err(RecvTimeoutError::Disconnected) => return,
        Err(RecvTimeoutError::Timeout) => {}
    }

    let mut renderer = Renderer::new();
    let mut frame = 0;
    loop {
        renderer.render(FRAMES[frame], label, started.elapsed(), sink.columns());
        if !sink.write_bytes(renderer.output.as_bytes()) {
            return;
        }
        frame = (frame + 1) % FRAMES.len();
        match stop.recv_timeout(interval) {
            Ok(()) | Err(RecvTimeoutError::Disconnected) => break,
            Err(RecvTimeoutError::Timeout) => {}
        }
    }
    if renderer.clear(sink.columns()) {
        let _ = sink.write_bytes(renderer.output.as_bytes());
    }
}

struct Renderer {
    text: String,
    output: String,
    previous: usize,
}

impl Renderer {
    fn new() -> Self {
        Self {
            text: String::with_capacity(96),
            output: String::with_capacity(128),
            previous: 0,
        }
    }

    fn render(&mut self, spinner: char, label: &str, elapsed: Duration, columns: usize) {
        self.text.clear();
        self.text.push_str("  ");
        let glyph_start = self.text.len();
        self.text.push(spinner);
        let glyph_end = self.text.len();
        let _ = write!(self.text, "  {label}  ");
        let time_start = self.text.len();
        let _ = write!(self.text, "{:.1}s", elapsed.as_secs_f64());

        let limit = columns.saturating_sub(1);
        let mut end = 0;
        let mut visible = 0;
        for (cell, (byte, ch)) in self.text.char_indices().take(limit).enumerate() {
            end = byte + ch.len_utf8();
            visible = cell + 1;
        }
        self.text.truncate(end);
        let glyph_start = glyph_start.min(end);
        let glyph_end = glyph_end.min(end);
        let time_start = time_start.min(end);

        self.output.clear();
        self.output.push('\r');
        self.output.push_str(&self.text[..glyph_start]);
        if glyph_start < glyph_end {
            self.output.push_str(VIOLET_BOLD);
            self.output.push_str(&self.text[glyph_start..glyph_end]);
            self.output.push_str(RESET);
        }
        self.output.push_str(&self.text[glyph_end..time_start]);
        if time_start < end {
            self.output.push_str(DIM);
            self.output.push_str(&self.text[time_start..]);
            self.output.push_str(RESET);
        }
        let padding = self.previous.min(limit).saturating_sub(visible);
        self.output.extend(repeat_n(' ', padding));
        self.previous = visible;
    }

    fn clear(&mut self, columns: usize) -> bool {
        if self.previous == 0 {
            return false;
        }
        self.output.clear();
        self.output.push('\r');
        let visible = self.previous.min(columns.saturating_sub(1));
        self.output.extend(repeat_n(' ', visible));
        self.output.push('\r');
        self.previous = 0;
        true
    }
}

fn stderr_columns() -> usize {
    #[cfg(unix)]
    if let Ok(size) = tcgetwinsize(io::stderr())
        && size.ws_col > 0
    {
        return usize::from(size.ws_col);
    }
    env::var("COLUMNS")
        .ok()
        .and_then(|width| width.parse().ok())
        .filter(|width| *width > 0)
        .unwrap_or(80)
}

#[cfg(test)]
mod tests {
    use std::sync::mpsc;
    use std::thread;
    use std::time::{Duration, Instant};

    use super::{FRAMES, Renderer, SpinnerSink, run_loop};
    use crate::report;

    struct VecSink {
        columns: usize,
        bytes: Vec<u8>,
    }

    impl SpinnerSink for VecSink {
        fn columns(&self) -> usize {
            self.columns
        }

        fn write_bytes(&mut self, bytes: &[u8]) -> bool {
            self.bytes.extend_from_slice(bytes);
            true
        }
    }

    #[test]
    fn fast_work_finishes_within_delay_without_writing_anything() {
        let (tx, rx) = mpsc::sync_channel(1);
        let mut sink = VecSink {
            columns: 80,
            bytes: Vec::new(),
        };
        tx.send(()).expect("signal immediate stop");
        run_loop(
            &rx,
            "evaluating",
            Instant::now(),
            Duration::from_millis(150),
            Duration::from_millis(20),
            &mut sink,
        );
        assert!(sink.bytes.is_empty(), "fast work must emit zero bytes");
    }

    #[test]
    fn slow_work_renders_frames_and_clears_line_cleanly_on_stop() {
        let (tx, rx) = mpsc::sync_channel(1);
        let handle = thread::spawn(move || {
            let mut sink = VecSink {
                columns: 80,
                bytes: Vec::new(),
            };
            run_loop(
                &rx,
                "comparing",
                Instant::now(),
                Duration::from_millis(10),
                Duration::from_millis(10),
                &mut sink,
            );
            sink.bytes
        });
        thread::sleep(Duration::from_millis(45));
        tx.send(()).expect("stop spinner");
        let output = String::from_utf8(handle.join().expect("join spinner")).expect("UTF-8");
        let plain = report::strip_ansi(&output);
        assert!(plain.contains("comparing"), "got {plain:?}");
        assert!(
            FRAMES.iter().any(|&frame| plain.contains(frame)),
            "expected braille frame in {plain:?}"
        );
        assert!(
            plain.ends_with('\r') && !plain.contains('\n'),
            "spinner clears in place without newlines: {plain:?}"
        );
    }

    #[test]
    fn frames_clamp_to_width_and_erase_shorter_tails() {
        for width in [1_usize, 10, 24, 80] {
            let mut renderer = Renderer::new();
            for label in ["switching backend", "ok"] {
                let previous = renderer.previous;
                renderer.render(FRAMES[0], label, Duration::from_millis(1200), width);
                let plain = report::strip_ansi(&renderer.output);
                let body = plain.strip_prefix('\r').expect("frame starts with CR");
                assert!(!body.contains('\n'));
                assert!(!body.contains('\r'));
                assert!(body.chars().count() < width);
                assert_eq!(
                    body.chars().count(),
                    previous.max(renderer.previous).min(width - 1)
                );
            }
            if width > 1 {
                assert!(renderer.clear(width));
                let plain = report::strip_ansi(&renderer.output);
                assert!(plain.starts_with('\r') && plain.ends_with('\r'));
                assert!(plain[1..plain.len() - 1].chars().all(|ch| ch == ' '));
            }
        }
    }
}
