use std::cell::{Cell, RefCell};
use std::rc::Rc;

/// What happened on the board, with the time of its clock in microseconds. A
/// copy adds to the same trace.
#[derive(Debug, Clone, Default)]
pub(crate) struct Trace {
    now: Rc<Cell<i64>>,
    lines: Rc<RefCell<Vec<String>>>,
}

impl Trace {
    pub(crate) fn now(&self) -> i64 {
        self.now.get()
    }

    pub(crate) fn set_now(&self, micros: i64) {
        self.now.set(micros);
    }

    pub(crate) fn add(&self, line: impl AsRef<str>) {
        let line = format!("{} {}", self.now(), line.as_ref());
        self.lines.borrow_mut().push(line);
    }

    /// The trace of the board after a reset: it goes on from here with a clock
    /// at zero, and what is left of the old board adds nothing to it.
    pub(crate) fn after_reset(&self) -> Self {
        Self {
            now: Rc::default(),
            lines: Rc::new(RefCell::new(self.take())),
        }
    }

    pub(crate) fn take(&self) -> Vec<String> {
        self.lines.take()
    }
}
