//! The signature belongs below the line, never in the text a history hint inserts.
//! Keep one pending request while the compiler (or a remote server) is busy.
use std::io;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, mpsc};
use std::thread;
use std::time::Duration;

use flick_core::ide::Help;
use reedline::{Color, RepaintSignal, StatusLine};

use super::engine::SignatureHandle;

#[derive(Clone, PartialEq, Eq)]
struct Query {
    text: String,
    cursor: usize,
    epoch: u64,
}

#[derive(Default)]
struct State {
    query: Option<Query>,
    answer: Option<Help>,
}

pub(super) struct Signatures {
    epoch: Arc<AtomicU64>,
    state: Arc<Mutex<State>>,
    wake: mpsc::SyncSender<()>,
}

impl Signatures {
    pub fn new(
        lookup: SignatureHandle,
        epoch: Arc<AtomicU64>,
        repaint: RepaintSignal,
    ) -> io::Result<Self> {
        let state = Arc::<Mutex<State>>::default();
        let pending = Arc::clone(&state);
        let (wake, requests) = mpsc::sync_channel(1);
        thread::Builder::new()
            .name("flick-repl-signature".to_owned())
            .spawn(move || {
                while requests.recv().is_ok() {
                    loop {
                        match requests.recv_timeout(Duration::from_millis(80)) {
                            Ok(()) => {}
                            Err(mpsc::RecvTimeoutError::Disconnected) => return,
                            Err(mpsc::RecvTimeoutError::Timeout) => break,
                        }
                    }
                    let Some(query) = pending.lock().ok().and_then(|s| s.query.clone()) else {
                        continue;
                    };
                    let help = lookup(&query.text, u32::try_from(query.cursor).unwrap_or(u32::MAX));
                    if let Ok(mut current) = pending.lock()
                        && current.query.as_ref() == Some(&query)
                    {
                        current.answer = help;
                        repaint.request_repaint();
                    }
                }
            })?;
        Ok(Self { epoch, state, wake })
    }
}

impl StatusLine for Signatures {
    fn status(&mut self, line: &str, pos: usize, _: u16, color: bool) -> String {
        let Ok(mut state) = self.state.lock() else {
            return String::new();
        };
        let epoch = self.epoch.load(Ordering::Acquire);
        if state
            .query
            .as_ref()
            .is_some_and(|q| q.epoch == epoch && q.cursor == pos && q.text == line)
        {
            return state
                .answer
                .as_ref()
                .map_or_else(String::new, |help| render(help, color));
        }
        state.answer = None;
        state.query = None;
        if line.len() <= 8192 && pos > 0 && !line.trim().is_empty() {
            state.query = Some(Query {
                text: line.to_owned(),
                cursor: pos,
                epoch,
            });
            let _ = self.wake.try_send(());
        }
        String::new()
    }
}

fn render(help: &Help, color: bool) -> String {
    let Some(&(from, to)) = help.params.get(help.active) else {
        return help.label.clone();
    };
    let (from, to) = (from as usize, to as usize);
    let Some(active) = help.label.get(from..to) else {
        return help.label.clone();
    };
    let marked = if color {
        Color::Cyan.bold().underline().paint(active).to_string()
    } else {
        format!("[{active}]")
    };
    format!("{}{marked}{}", &help.label[..from], &help.label[to..])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn active_argument_uses_byte_offsets_and_never_injects_ansi_in_plain_mode() {
        let mut help = Help {
            label: "f : α -> List α -> α".into(),
            params: vec![(4, 6), (10, 17)],
            active: 1,
        };
        assert_eq!(render(&help, false), "f : α -> [List α] -> α");
        let colored = render(&help, true);
        assert!(colored.starts_with("f : α -> \x1b["));
        assert!(colored.contains("List α\x1b["));
        help.params[1].1 -= 1;
        assert_eq!(render(&help, true), help.label);
    }

    #[test]
    fn changing_the_cursor_or_revision_hides_an_old_answer() {
        let mut editor = reedline::Reedline::create();
        let epoch = Arc::new(AtomicU64::new(0));
        let (seen, requests) = mpsc::channel();
        let mut status = Signatures::new(
            Arc::new(move |_, at| {
                seen.send(at).ok()?;
                Some(Help {
                    label: at.to_string(),
                    params: vec![],
                    active: 0,
                })
            }),
            epoch.clone(),
            editor.repaint_signal(),
        )
        .expect("start signature worker");
        assert_eq!(status.status("f 1 ", 2, 80, false), "");
        assert_eq!(status.status("f 1 ", 4, 80, false), "");
        assert_eq!(
            requests
                .recv_timeout(Duration::from_secs(3))
                .expect("receive the latest cursor offset"),
            4
        );
        for _ in 0..200 {
            if status.status("f 1 ", 4, 80, false) == "4" {
                epoch.fetch_add(1, Ordering::Release);
                assert_eq!(status.status("f 1 ", 4, 80, false), "");
                assert_eq!(status.status("", 0, 80, false), "");
                return;
            }
            thread::sleep(Duration::from_millis(5));
        }
        panic!("no signature after worker completed");
    }
}
