//! What a debugged run knows of the frames of each fiber.

use std::collections::BTreeMap;
use std::mem;

use flick_core::ir::memory::{CodeId, MemorySpan};

use super::{Line, Site};

/// What the run knows of one frame, by depth.
#[derive(Debug, Clone, Copy)]
pub(super) struct FrameMark {
    /// The line it last executed. Entering another line stops on a
    /// breakpoint of that line.
    pub line: Option<Line>,
    /// How many of the frames up to it are functions of their own rather than
    /// helpers their callers called, which stepping treats as part of those.
    counted: usize,
    /// The prologue span of the function it runs, a helper's included.
    pub prologue: Option<MemorySpan>,
    /// The code it runs.
    code: CodeId,
    /// The run began in the middle of this frame and has not seen a line of
    /// it: the first one is not entered, and its values may be used up.
    pub midway: bool,
}

/// A fiber, the number of its counted frames and of all of them.
#[derive(Debug, Clone, Copy)]
pub(super) struct Position {
    pub fiber: usize,
    pub depth: usize,
    pub frames: usize,
}

#[derive(Debug, Default)]
pub(super) struct Marks {
    /// The fiber that runs, and its frames.
    fiber: usize,
    frames: Vec<FrameMark>,
    /// The frames of the others.
    parked: BTreeMap<usize, Vec<FrameMark>>,
}

impl Marks {
    /// Where the run is; `None` before it runs, and where its fiber ended.
    pub fn position(&self) -> Option<Position> {
        self.frames.last().map(|top| Position {
            fiber: self.fiber,
            depth: top.counted,
            frames: self.frames.len(),
        })
    }

    pub fn fiber_ended(&mut self, fiber: usize) {
        self.parked.remove(&fiber);
        if self.fiber == fiber {
            self.frames.clear();
        }
    }

    /// Brings the marks to the stack of `site` and returns the top one.
    /// `helper` tells whether the frame at a depth the run has not seen runs a
    /// generated helper.
    pub fn track(&mut self, site: &Site<'_>, helper: impl Fn(usize) -> bool) -> &mut FrameMark {
        self.switch(site.fiber);
        let depth = site.depth;
        let seen = self.frames.len();
        let midway = seen == 0 && !site.entry;
        self.frames.truncate(depth);
        while self.frames.len() + 1 < depth {
            let counted = self.counted() + usize::from(!helper(self.frames.len()));
            self.frames.push(FrameMark {
                line: None,
                counted,
                prologue: None,
                code: site.code,
                midway: false,
            });
        }
        // A frame seen at this depth before was replaced by a tail call;
        // otherwise this one was called by the frame below.
        let replaced = (site.entry && seen >= depth)
            .then(|| self.frames.pop())
            .flatten();
        if self.frames.len() < depth {
            let own = FrameMark {
                line: None,
                counted: self.counted() + usize::from(!site.helper),
                prologue: site.prologue,
                code: site.code,
                midway,
            };
            let caller = self.frames.last().copied();
            let mark = match (site.entry && site.helper, replaced, caller) {
                (false, _, _) | (true, None, None) => own,
                // Another turn of a loop enters its lines again.
                (true, Some(replaced), _) if replaced.code == site.code => FrameMark {
                    line: None,
                    ..replaced
                },
                (true, Some(replaced), _) => FrameMark {
                    code: site.code,
                    ..replaced
                },
                (true, None, Some(caller)) => FrameMark {
                    code: site.code,
                    ..caller
                },
            };
            self.frames.push(mark);
        }
        self.frames.last_mut().expect("a running frame")
    }

    /// Brings the marks to `fiber`, which runs now.
    pub fn switch(&mut self, fiber: usize) {
        if fiber != self.fiber {
            let frames = self.parked.remove(&fiber).unwrap_or_default();
            let left = mem::replace(&mut self.frames, frames);
            if !left.is_empty() {
                self.parked.insert(self.fiber, left);
            }
            self.fiber = fiber;
        }
    }

    fn counted(&self) -> usize {
        self.frames.last().map_or(0, |frame| frame.counted)
    }
}
