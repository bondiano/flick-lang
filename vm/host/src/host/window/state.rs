//! A frame is a single-use command recording. Only the event loop acquires a
//! surface texture, and never keeps it across a callback, even on a VM pause.
use super::input::{Event, Input};
use super::{Failure, next_id};
use std::mem;

#[derive(Debug)]
struct Frame {
    id: i64,
    epoch: u64,
    clear: Option<wgpu::Color>,
}

#[derive(Debug)]
pub(super) struct State {
    pub input: Input,
    pub size: (u32, u32),
    pub closed: bool,
    pub ready: bool,
    pub surface_format: Option<wgpu::TextureFormat>,
    pub failure: Option<Failure>,
    epoch: u64,
    frame: Option<Frame>,
    retry: bool,
    pub pending: Option<wgpu::Color>,
}

impl State {
    pub fn new(capacity: usize) -> Self {
        Self {
            input: Input::new(capacity),
            size: (0, 0),
            closed: false,
            ready: false,
            surface_format: None,
            failure: None,
            epoch: 0,
            frame: None,
            retry: false,
            pending: None,
        }
    }

    pub fn resize(&mut self, size: (u32, u32)) {
        self.size = size;
        self.epoch = self.epoch.wrapping_add(1);
        self.pending = None;
        self.retry = false;
        self.input.push(Event::Resized(size.0, size.1));
        if !self.minimized() {
            self.input.push(Event::Redraw);
        }
    }

    // Covering the window with another app is not a resize. Some desktops
    // also report occlusion when minimizing without sending a zero size.
    pub fn visibility(
        &mut self,
        occluded: bool,
        minimized: Option<bool>,
        size: (u32, u32),
    ) -> bool {
        if occluded && minimized == Some(true) {
            self.resize((0, 0));
        } else if !occluded && self.minimized() {
            self.resize(size);
            return true;
        }
        false
    }

    pub fn minimized(&self) -> bool {
        self.size.0 == 0 || self.size.1 == 0
    }

    pub fn close(&mut self) {
        self.closed = true;
        self.frame = None;
        self.pending = None;
        self.input.close();
    }

    pub fn check(&self) -> Result<(), Failure> {
        if self.closed {
            return Err(super::closed());
        }
        if let Some(error) = &self.failure {
            return Err(error.clone());
        }
        Ok(())
    }

    pub fn frame_id(&self) -> Option<i64> {
        self.frame.as_ref().map(|frame| frame.id)
    }

    pub fn acquire(&mut self) -> Result<i64, Failure> {
        self.check()?;
        if self.frame.is_some() {
            return Err(Failure::new("Invalid", "a frame is already open"));
        }
        if self.minimized() || self.pending.is_some() {
            self.retry = true;
            return Err(Failure::new("Timeout", "window is not ready to draw"));
        }
        let id = next_id()?;
        self.frame = Some(Frame {
            id,
            epoch: self.epoch,
            clear: None,
        });
        Ok(id)
    }

    pub fn clear(&mut self, id: i64, color: wgpu::Color) -> Result<(), Failure> {
        self.check()?;
        let frame = self
            .frame
            .as_mut()
            .filter(|f| f.id == id)
            .ok_or_else(super::closed)?;
        if frame.epoch != self.epoch {
            return Err(outdated());
        }
        frame.clear = Some(color);
        Ok(())
    }

    pub fn abandon(&mut self, id: i64) {
        self.frame.take_if(|f| f.id == id);
    }

    pub fn finish(&mut self, id: i64, present: bool) -> Result<bool, Failure> {
        let frame = self
            .frame
            .take_if(|f| f.id == id)
            .ok_or_else(super::closed)?;
        if !present {
            return Ok(false);
        }
        self.check()?;
        if frame.epoch != self.epoch {
            return Err(outdated());
        }
        let color = frame
            .clear
            .ok_or_else(|| Failure::new("Invalid", "empty frame"))?;
        self.pending = Some(color);
        Ok(true)
    }

    pub fn presented(&mut self) {
        if mem::take(&mut self.retry) {
            self.input.push(Event::Redraw);
        }
    }
}

fn outdated() -> Failure {
    Failure::new("Outdated", "the window changed while recording a frame")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_a_current_frame_can_be_presented_once() {
        let mut state = State::new(4);
        state.resize((800, 500));
        let id = state.acquire().expect("frame");
        assert_eq!(state.acquire().expect_err("nested").reason, "Invalid");
        assert_eq!(
            state.finish(id + 1, true).expect_err("foreign").reason,
            "Closed"
        );
        state.clear(id, wgpu::Color::BLUE).expect("color");
        assert!(state.finish(id, true).expect("wake"));
        assert_eq!(state.finish(id, true).expect_err("twice").reason, "Closed");
        state.abandon(id);
        assert_eq!(state.pending.take(), Some(wgpu::Color::BLUE));
        let next = state.acquire().expect("next frame");
        state.abandon(id);
        assert!(!state.finish(next, false).expect("discard"));
        assert!(state.pending.is_none());
    }

    #[test]
    fn cancellation_and_failed_or_invalidated_frames_never_replace_displayed_color() {
        let mut state = State::new(1);
        assert_eq!(state.acquire().expect_err("zero").reason, "Timeout");
        state.resize((1, 1));
        let id = state.acquire().expect("acquire");
        state.abandon(id);
        state.abandon(id);
        assert!(state.frame_id().is_none());
        let id = state.acquire().expect("acquire");
        assert_eq!(state.finish(id, true).expect_err("empty").reason, "Invalid");
        let id = state.acquire().expect("acquire");
        state.clear(id, wgpu::Color::GREEN).expect("clear");
        state.resize((0, 0));
        state.resize((1, 1));
        assert_eq!(
            state.finish(id, true).expect_err("stale").reason,
            "Outdated"
        );
        let id = state.acquire().expect("new size");
        state.clear(id, wgpu::Color::RED).expect("clear");
        state.finish(id, true).expect("present");
        state.resize((2, 1));
        assert!(state.pending.is_none());
        state.close();
        assert_eq!(state.acquire().expect_err("closed").reason, "Closed");
    }

    #[test]
    fn occlusion_is_not_minimization_and_does_not_invalidate_pending_frames() {
        let mut state = State::new(8);
        state.resize((800, 500));
        let id = state.acquire().expect("frame");
        state.clear(id, wgpu::Color::BLUE).expect("color");
        state.finish(id, true).expect("present");
        state.visibility(true, Some(false), (800, 500));
        assert_eq!(state.pending, Some(wgpu::Color::BLUE));
        state.visibility(true, Some(true), (800, 500));
        assert!(state.minimized());
        assert_eq!(state.acquire().expect_err("hidden").reason, "Timeout");
        state.visibility(false, Some(false), (800, 500));
        assert!(!state.minimized());
        assert!(state.pending.is_none());
        assert!(state.acquire().is_ok());
    }
}
