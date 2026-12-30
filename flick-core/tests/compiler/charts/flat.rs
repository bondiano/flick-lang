//! The machine of `Desk.fl` as a flat one, written from its description and
//! apart from the compiler: each state with what it does with an event, the
//! commands in their order.

use std::collections::VecDeque;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum At {
    Clean,
    Dirty(i32),
    Closed(i32),
}

impl At {
    fn shown(self) -> String {
        match self {
            At::Clean => "Open.Clean { edits = 0 }".into(),
            At::Dirty(edits) => format!("Open.Dirty {{ edits = {edits} }}"),
            At::Closed(edits) => format!("Closed {{ edits = {edits} }}"),
        }
    }

    /// What each event it takes leads to.
    fn next(self) -> Vec<(&'static str, At, String)> {
        let soft = "Close { force = false }";
        let hard = "Close { force = true }";
        match self {
            At::Clean => vec![
                ("Edit", At::Dirty(1), "Start".into()),
                ("Refresh", At::Clean, "Hidden, Shown".into()),
                // nothing is to save, and only `Notify` says something
                (soft, At::Clean, "Notified".into()),
                (hard, At::Clean, "Notified".into()),
            ],
            At::Dirty(edits) => vec![
                // the state inside takes two, and the one around the others
                (
                    "Edit",
                    At::Dirty(if edits < 2 { edits + 1 } else { edits }),
                    String::new(),
                ),
                ("Refresh", self, "Stop, Flush, Start".into()),
                (soft, At::Clean, format!("Stop, Saved {edits}, Notified")),
                (hard, At::Closed(edits), "Stop, Hidden".into()),
            ],
            At::Closed(_) => Vec::new(),
        }
    }
}

/// The states that it can reach and the steps between them.
pub fn graph() -> Vec<String> {
    let mut lines = vec!["start: Open.Clean { edits = 0 } [Shown]".to_owned()];
    let mut seen = vec![At::Clean];
    let mut waiting = VecDeque::from([At::Clean]);
    while let Some(at) = waiting.pop_front() {
        for (event, to, commands) in at.next() {
            lines.push(format!(
                "{}: {event} -> {} [{commands}]",
                at.shown(),
                to.shown()
            ));
            if !seen.contains(&to) {
                seen.push(to);
                waiting.push_back(to);
            }
        }
    }
    lines.extend(seen.iter().map(|at| at.shown()));
    lines.sort();
    lines
}
