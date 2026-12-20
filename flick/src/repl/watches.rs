//! Pinned project expressions (`:watch`, `:watches`, `:unwatch`): their
//! store, rendering and command dispatch. The engine computes each value in
//! an isolated VM against the accepted project revision; this module only
//! keeps the latest result of each watch and never lets an older revision
//! overwrite a newer one.
// Only the VM engine keeps watches; other builds use the commands alone.
#![cfg_attr(not(feature = "vm"), allow(dead_code))]

use std::fmt::Write as _;
use std::io::{self, Write};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use flick_core::repl::ProjectRevision;

use super::dispatch::record_error;
use super::engine::{ReplEngine, StructuredDiag};
use super::{DispatchOutcome, DispatchState};

/// What a [`ReplEngine::watch`] call asks for.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WatchOp {
    /// Check, calculate and pin an expression.
    Add(String),
    /// Every pinned expression, oldest first.
    List,
    /// Unpin the watch with this id.
    Remove(u32),
}

/// The answer to a [`WatchOp`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WatchReply {
    /// The new watch after [`WatchOp::Add`], every watch after [`WatchOp::List`].
    Watches(Vec<Watch>),
    /// The watch [`WatchOp::Remove`] unpinned.
    Removed(u32),
    /// Nothing changed, and why.
    Refused(WatchFailure),
}

/// Why a watch gave no value: the message the REPL prints and, when the
/// expression did not check, its diagnostics, with offsets into the expression.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WatchFailure {
    pub message: String,
    pub diagnostics: Vec<StructuredDiag>,
}

impl From<String> for WatchFailure {
    fn from(message: String) -> Self {
        Self {
            message,
            diagnostics: Vec::new(),
        }
    }
}

/// A value a watch computed at one accepted project revision.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WatchValue {
    /// The structural value, as the REPL prints it.
    pub value: String,
    /// Its type signature.
    pub ty: String,
    /// The accepted revision it was computed from.
    pub revision: ProjectRevision,
}

/// What the latest calculation of a watch gave.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WatchStatus {
    /// `last` is the value of the newest revision calculated.
    Current,
    /// The calculation at `revision` failed; `last` is kept.
    Failed {
        revision: ProjectRevision,
        failure: WatchFailure,
    },
    /// The calculation at `revision` was interrupted; `last` is kept.
    Interrupted { revision: ProjectRevision },
    /// The latest save was not accepted; `last` is kept.
    Kept { reason: String },
    /// Nothing `last` was computed from changed by `revision`, so it was
    /// carried forward without running.
    Carried { revision: ProjectRevision },
}

/// One pinned expression and its latest result.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Watch {
    pub id: u32,
    pub expr: String,
    /// The newest value computed, with its revision.
    pub last: Option<WatchValue>,
    pub status: WatchStatus,
    /// The newest revision a result was recorded for.
    attempted: ProjectRevision,
}

impl Watch {
    /// The newest revision a result was recorded for.
    #[must_use]
    pub const fn attempted(&self) -> ProjectRevision {
        self.attempted
    }
}

/// One calculation of a watch that got past the static checks.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Attempt {
    Value {
        value: String,
        ty: String,
    },
    Failed(WatchFailure),
    Interrupted,
    /// The last value still holds: nothing it was computed from changed.
    Carried,
}

/// The watches of one session, in the order they were added.
#[derive(Debug, Default)]
pub struct WatchSet {
    next_id: u32,
    watches: Vec<Watch>,
}

impl WatchSet {
    #[must_use]
    pub fn list(&self) -> &[Watch] {
        &self.watches
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.watches.is_empty()
    }

    /// Pins `expr` with its first calculation at `revision`.
    pub fn add(&mut self, expr: &str, revision: ProjectRevision, attempt: Attempt) -> Watch {
        self.next_id += 1;
        self.watches.push(Watch {
            id: self.next_id,
            expr: expr.to_owned(),
            last: None,
            status: WatchStatus::Current,
            attempted: ProjectRevision::NONE,
        });
        self.record(self.next_id, revision, attempt);
        self.watches.last().cloned().expect("the watch just added")
    }

    pub fn remove(&mut self, id: u32) -> bool {
        let before = self.watches.len();
        self.watches.retain(|w| w.id != id);
        self.watches.len() != before
    }

    /// Records a calculation of watch `id` at `revision`. A result of an
    /// older revision than one already recorded is dropped, so a superseded
    /// or cancelled calculation never replaces a newer result.
    pub fn record(&mut self, id: u32, revision: ProjectRevision, attempt: Attempt) {
        let Some(watch) = self.watches.iter_mut().find(|w| w.id == id) else {
            return;
        };
        if revision < watch.attempted {
            return;
        }
        watch.attempted = revision;
        watch.status = match attempt {
            Attempt::Value { value, ty } => {
                watch.last = Some(WatchValue {
                    value,
                    ty,
                    revision,
                });
                WatchStatus::Current
            }
            Attempt::Failed(failure) => WatchStatus::Failed { revision, failure },
            Attempt::Interrupted => WatchStatus::Interrupted { revision },
            Attempt::Carried => WatchStatus::Carried { revision },
        };
    }

    /// Marks every watch as kept after a save that was not accepted.
    pub fn keep_all(&mut self, reason: &str) {
        for watch in &mut self.watches {
            watch.status = WatchStatus::Kept {
                reason: reason.to_owned(),
            };
        }
    }

    /// `text` followed by one rendered line per watch.
    #[must_use]
    pub fn append_to(&self, text: String) -> String {
        self.watches.iter().fold(text, |mut out, watch| {
            out.push('\n');
            out.push_str(&render(watch));
            out
        })
    }
}

/// `#1 expr = value : Type (rev 2)`, `(rev 3, carried from rev 2)` for a
/// value no edit reached, then any failure message, indented.
#[must_use]
pub fn render(watch: &Watch) -> String {
    let mut out = format!("#{} {}", watch.id, watch.expr);
    let mut note = Vec::new();
    if let Some(last) = &watch.last {
        let _ = write!(out, " = {} : {}", last.value, last.ty);
        let computed = last.revision.as_u64();
        note.push(match &watch.status {
            WatchStatus::Carried { revision } => {
                format!("rev {}, carried from rev {computed}", revision.as_u64())
            }
            _ => format!("rev {computed}"),
        });
    }
    let mut detail = None;
    match &watch.status {
        WatchStatus::Current | WatchStatus::Carried { .. } => {}
        WatchStatus::Failed { revision, failure } => {
            note.push(format!("rev {} failed", revision.as_u64()));
            detail = Some(&failure.message);
        }
        WatchStatus::Interrupted { revision } => {
            note.push(format!("rev {} interrupted", revision.as_u64()));
        }
        WatchStatus::Kept { reason } => note.push(format!("kept: {reason}")),
    }
    let _ = write!(out, " ({})", note.join("; "));
    if let Some(message) = detail {
        for line in message.lines() {
            let _ = write!(out, "\n  {line}");
        }
    }
    out
}

/// Runs `:watch <expr>`, `:watches` or `:unwatch <id>`.
pub(crate) fn dispatch_watch_command<E, WOut, WErr>(
    engine: &mut E,
    cmd: &str,
    rest: &str,
    state: &mut DispatchState,
    stdout: &mut WOut,
    stderr: &mut WErr,
    interrupt: &Arc<AtomicBool>,
) -> io::Result<DispatchOutcome>
where
    E: ReplEngine,
    WOut: Write,
    WErr: Write,
{
    let op = match (cmd, rest.trim()) {
        (":watch", "") => Err("usage: :watch <expr>"),
        (":watch", expr) => Ok(WatchOp::Add(expr.to_owned())),
        (":watches", "") => Ok(WatchOp::List),
        (":watches", _) => Err("usage: :watches"),
        (_, id) => id
            .trim_start_matches('#')
            .parse()
            .map(WatchOp::Remove)
            .map_err(|_| "usage: :unwatch <id>"),
    };
    let reply = match op {
        Ok(op) => {
            interrupt.store(false, Ordering::Release);
            let reply = engine.watch(op, Arc::clone(interrupt));
            interrupt.store(false, Ordering::Release);
            reply
        }
        Err(usage) => WatchReply::Refused(usage.to_owned().into()),
    };
    match reply {
        WatchReply::Watches(watches) if watches.is_empty() => writeln!(stdout, "no watches")?,
        WatchReply::Watches(watches) => {
            for watch in &watches {
                writeln!(stdout, "{}", render(watch))?;
            }
        }
        WatchReply::Removed(id) => writeln!(stdout, "removed watch #{id}")?,
        WatchReply::Refused(failure) => {
            writeln!(stderr, "{}", failure.message)?;
            stderr.flush()?;
            return Ok(record_error(state));
        }
    }
    stdout.flush()?;
    Ok(DispatchOutcome::Continue)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn value(v: &str) -> Attempt {
        Attempt::Value {
            value: v.to_owned(),
            ty: "Int".to_owned(),
        }
    }

    #[test]
    fn an_older_revision_never_replaces_a_newer_result() {
        let mut set = WatchSet::default();
        let watch = set.add("x", ProjectRevision::new(1), value("1"));
        set.record(watch.id, ProjectRevision::new(3), value("3"));
        set.record(watch.id, ProjectRevision::new(2), value("2"));
        set.record(watch.id, ProjectRevision::new(2), Attempt::Interrupted);
        assert_eq!(render(&set.list()[0]), "#1 x = 3 : Int (rev 3)");
    }

    #[test]
    fn failures_interruptions_and_rejected_saves_keep_the_last_value() {
        let mut set = WatchSet::default();
        let id = set.add("x", ProjectRevision::INITIAL, value("1")).id;
        set.record(id, ProjectRevision::new(2), Attempt::Interrupted);
        assert_eq!(
            render(&set.list()[0]),
            "#1 x = 1 : Int (rev 1; rev 2 interrupted)"
        );
        set.record(
            id,
            ProjectRevision::new(3),
            Attempt::Failed("boom\nat 2".to_owned().into()),
        );
        assert_eq!(
            render(&set.list()[0]),
            "#1 x = 1 : Int (rev 1; rev 3 failed)\n  boom\n  at 2"
        );
        set.keep_all("save rejected");
        assert_eq!(
            render(&set.list()[0]),
            "#1 x = 1 : Int (rev 1; kept: save rejected)"
        );
    }

    #[test]
    fn a_carried_value_names_both_revisions_and_never_goes_back() {
        let mut set = WatchSet::default();
        let id = set.add("x", ProjectRevision::new(2), value("2")).id;
        set.record(id, ProjectRevision::new(3), Attempt::Carried);
        set.record(id, ProjectRevision::new(4), Attempt::Carried);
        assert_eq!(
            render(&set.list()[0]),
            "#1 x = 2 : Int (rev 4, carried from rev 2)"
        );
        set.record(id, ProjectRevision::new(3), value("3"));
        set.record(id, ProjectRevision::new(3), Attempt::Carried);
        assert_eq!(
            render(&set.list()[0]),
            "#1 x = 2 : Int (rev 4, carried from rev 2)"
        );
        set.record(id, ProjectRevision::new(5), value("5"));
        assert_eq!(render(&set.list()[0]), "#1 x = 5 : Int (rev 5)");
    }

    #[test]
    fn ids_grow_and_removal_drops_only_that_watch() {
        let mut set = WatchSet::default();
        let first = set.add("a", ProjectRevision::INITIAL, value("1")).id;
        let second = set.add("b", ProjectRevision::INITIAL, value("2")).id;
        assert!(set.remove(first));
        assert!(!set.remove(first));
        let third = set.add("c", ProjectRevision::INITIAL, value("3")).id;
        let ids: Vec<u32> = set.list().iter().map(|w| w.id).collect();
        assert_eq!(ids, [second, third]);
        assert_eq!(third, 3);
    }
}
