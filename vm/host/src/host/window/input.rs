//! Only input crosses threads. A paused VM cannot accumulate OS callbacks or
//! block redraw. Reserve one extra slot for synchronizing a gap in the stream.
use std::collections::{BTreeSet, VecDeque};
use std::mem;

#[derive(Debug, PartialEq)]
pub(super) enum Event {
    KeyDown(String, bool),
    KeyUp(String),
    PointerMove(f64, f64),
    PointerDown(String),
    PointerUp(String),
    Resized(u32, u32),
    ScaleChanged(f64),
    CloseRequested,
    Redraw,
    Overflow {
        keys: Vec<String>,
        buttons: Vec<String>,
    },
}

#[derive(Debug)]
pub(super) struct Input {
    queue: VecDeque<Event>,
    capacity: usize,
    keys: BTreeSet<String>,
    buttons: BTreeSet<String>,
    gap: bool,
    queued_snapshot: bool,
    closed: bool,
}

impl Input {
    pub(super) fn new(capacity: usize) -> Self {
        Self {
            queue: VecDeque::new(),
            capacity,
            keys: BTreeSet::new(),
            buttons: BTreeSet::new(),
            gap: false,
            queued_snapshot: false,
            closed: false,
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.queue.is_empty()
    }

    pub(super) fn push(&mut self, event: Event) {
        if self.closed {
            return;
        }
        match &event {
            Event::KeyDown(key, _) => {
                self.keys.insert(key.clone());
            }
            Event::KeyUp(key) => {
                self.keys.remove(key);
            }
            Event::PointerDown(button) => {
                self.buttons.insert(button.clone());
            }
            Event::PointerUp(button) => {
                self.buttons.remove(button);
            }
            _ => {}
        }
        if self.gap {
            return;
        }
        if matches!(
            (self.queue.back(), &event),
            (Some(Event::PointerMove(..)), Event::PointerMove(..))
                | (Some(Event::Resized(..)), Event::Resized(..))
                | (Some(Event::Redraw), Event::Redraw)
        ) {
            self.queue.pop_back();
        }
        if self.queue.len() < self.capacity + usize::from(self.queued_snapshot) {
            self.queue.push_back(event);
        } else {
            self.gap = true;
        }
    }

    pub(super) fn pop(&mut self) -> Option<Event> {
        let next = self.queue.pop_front();
        if matches!(next, Some(Event::Overflow { .. })) {
            self.queued_snapshot = false;
        }
        if self.gap && !self.queued_snapshot {
            self.queue.push_back(Event::Overflow {
                keys: self.keys.iter().cloned().collect(),
                buttons: self.buttons.iter().cloned().collect(),
            });
            self.gap = false;
            self.queued_snapshot = true;
        }
        next
    }

    pub(super) fn focus_lost(&mut self) {
        for key in mem::take(&mut self.keys) {
            self.push(Event::KeyUp(key));
        }
        for button in mem::take(&mut self.buttons) {
            self.push(Event::PointerUp(button));
        }
    }

    pub(super) fn close(&mut self) {
        if !self.closed {
            self.closed = true;
            self.gap = false;
            self.queue.clear();
            self.queue.push_back(Event::CloseRequested);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Event, Input};

    #[test]
    fn paused_consumer_sees_earliest_events_then_a_snapshot_before_later_input() {
        let mut input = Input::new(2);
        input.push(Event::KeyDown("Space".into(), false));
        input.push(Event::PointerDown("Left".into()));
        input.push(Event::KeyUp("Space".into()));
        for i in 0..10_000 {
            input.push(Event::PointerMove(f64::from(i), 0.));
        }
        assert_eq!(input.pop(), Some(Event::KeyDown("Space".into(), false)));
        input.push(Event::KeyDown("KeyA".into(), false));
        assert_eq!(input.pop(), Some(Event::PointerDown("Left".into())));
        assert_eq!(
            input.pop(),
            Some(Event::Overflow {
                keys: vec![],
                buttons: vec!["Left".into()],
            })
        );
        assert_eq!(input.pop(), Some(Event::KeyDown("KeyA".into(), false)));
        assert_eq!(input.pop(), None);
    }

    #[test]
    fn focus_loss_in_a_second_gap_cannot_leave_held_keys_or_buttons() {
        let mut input = Input::new(1);
        input.push(Event::KeyDown("Space".into(), false));
        input.push(Event::PointerDown("Right".into()));
        assert_eq!(input.pop(), Some(Event::KeyDown("Space".into(), false)));
        input.push(Event::KeyDown("KeyZ".into(), false));
        input.focus_lost();
        assert_eq!(input.queue.len(), 2);
        assert_eq!(
            input.pop(),
            Some(Event::Overflow {
                keys: vec!["Space".into()],
                buttons: vec!["Right".into()],
            })
        );
        assert_eq!(input.pop(), Some(Event::KeyDown("KeyZ".into(), false)));
        assert_eq!(
            input.pop(),
            Some(Event::Overflow {
                keys: vec![],
                buttons: vec![]
            })
        );
        assert_eq!(input.pop(), None);
    }

    #[test]
    fn close_is_delivered_even_if_paused_and_full() {
        let mut input = Input::new(1);
        input.push(Event::KeyDown("Space".into(), false));
        input.push(Event::KeyUp("Space".into()));
        input.close();
        input.close();
        assert_eq!(input.pop(), Some(Event::CloseRequested));
        assert_eq!(input.pop(), None);
    }

    #[test]
    fn pointer_and_size_updates_do_not_jump_over_a_key() {
        let mut input = Input::new(4);
        input.push(Event::PointerMove(1., 2.));
        input.push(Event::PointerMove(3., 4.));
        input.push(Event::KeyDown("KeyA".into(), true));
        input.push(Event::PointerMove(5., 6.));
        input.push(Event::Resized(300, 200));
        input.push(Event::Resized(600, 400));
        assert_eq!(input.pop(), Some(Event::PointerMove(3., 4.)));
        assert_eq!(input.pop(), Some(Event::KeyDown("KeyA".into(), true)));
        assert_eq!(input.pop(), Some(Event::PointerMove(5., 6.)));
        assert_eq!(input.pop(), Some(Event::Resized(600, 400)));
        assert_eq!(input.pop(), None);
    }
}
