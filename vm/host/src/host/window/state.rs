//! A frame is a single-use command recording. Only the event loop acquires a
//! surface texture, and never keeps it across a callback, even on a VM pause.
use std::mem;
use std::sync::Arc;

use flick_vm_stdlib::{HostWakeHub, HostWakeKey};

use super::gpu::RetainedGpuHandle;
use super::gpu::frame_pass::{DeferredSeq, ResolvedFramePass, clear_pass};
use super::input::{Event, Input};
use super::{Failure, next_id};

#[derive(Clone, Debug)]
pub(super) enum FrameWork {
    Clear(wgpu::Color),
    Passes {
        size: (u32, u32),
        passes: Vec<ResolvedFramePass>,
        retained: Vec<RetainedGpuHandle>,
    },
}

#[derive(Debug)]
pub(super) struct PendingFrame {
    pub work: FrameWork,
    pub deferred_seqs: Vec<DeferredSeq>,
}

#[derive(Debug)]
pub(crate) struct FramePassBatch {
    pub device_id: i64,
    pub frame_id: i64,
    pub expected_size: (u32, u32),
    pub passes: Vec<ResolvedFramePass>,
    pub retained: Vec<RetainedGpuHandle>,
}

#[derive(Debug)]
struct Frame {
    id: i64,
    epoch: u64,
    work: Option<FrameWork>,
    deferred_seqs: Vec<DeferredSeq>,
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
    pub pending: Option<PendingFrame>,
    wake: Option<(i64, Arc<HostWakeHub>)>,
}

impl State {
    #[cfg(test)]
    pub fn new(capacity: usize) -> Self {
        Self::with_wake(capacity, 0, None)
    }

    pub fn with_wake(capacity: usize, window_id: i64, hub: Option<Arc<HostWakeHub>>) -> Self {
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
            wake: hub.map(|h| (window_id, h)),
        }
    }

    pub fn notify_ready(&self) {
        if let Some((id, hub)) = &self.wake {
            hub.notify(HostWakeKey::WindowReady(*id));
        }
    }

    pub fn notify_input(&self) {
        if let Some((id, hub)) = &self.wake {
            hub.notify(HostWakeKey::WindowInput(*id));
        }
    }

    pub fn push_input(&mut self, event: Event) {
        self.input.push(event);
        self.notify_input();
    }

    pub fn focus_lost(&mut self) {
        self.input.focus_lost();
        self.notify_input();
    }

    pub fn mark_ready(&mut self) {
        self.ready = true;
        self.notify_ready();
    }

    pub fn set_failure(&mut self, error: Failure) {
        self.failure = Some(error);
        self.notify_ready();
        self.notify_input();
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
        self.notify_input();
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
        self.notify_ready();
        self.notify_input();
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
            work: None,
            deferred_seqs: Vec::new(),
        });
        Ok(id)
    }

    pub fn check_frame_target(
        &self,
        window_device: i64,
        device_id: i64,
        frame_id: i64,
    ) -> Result<(u32, u32, wgpu::TextureFormat), Failure> {
        self.check()?;
        let frame = self
            .frame
            .as_ref()
            .filter(|f| f.id == frame_id)
            .ok_or_else(super::closed)?;
        if window_device != device_id {
            return Err(Failure::new(
                "Invalid",
                "window frame belongs to a different graphics device",
            ));
        }
        if frame.epoch != self.epoch {
            return Err(outdated());
        }
        if self.minimized() {
            return Err(Failure::new("Invalid", "window surface is minimized"));
        }
        let format = self
            .surface_format
            .ok_or_else(|| Failure::new("Invalid", "window surface is not ready"))?;
        Ok((self.size.0, self.size.1, format))
    }

    pub fn record_passes(
        &mut self,
        window_device: i64,
        batch: FramePassBatch,
        reserve_seq: impl FnOnce() -> Result<DeferredSeq, Failure>,
    ) -> Result<u64, Failure> {
        let (w, h, _) = self.check_frame_target(window_device, batch.device_id, batch.frame_id)?;
        if (w, h) != batch.expected_size {
            return Err(outdated());
        }
        let deferred = reserve_seq()?;
        let seq = deferred.seq();
        let frame = self.frame.as_mut().expect("checked active frame");
        match &mut frame.work {
            Some(FrameWork::Passes {
                size,
                passes,
                retained,
            }) if *size == batch.expected_size => {
                passes.extend(batch.passes);
                retained.extend(batch.retained);
            }
            Some(FrameWork::Clear(color)) => {
                let mut passes = Vec::with_capacity(batch.passes.len() + 1);
                passes.push(clear_pass(*color));
                passes.extend(batch.passes);
                frame.work = Some(FrameWork::Passes {
                    size: batch.expected_size,
                    passes,
                    retained: batch.retained,
                });
            }
            _ => {
                frame.work = Some(FrameWork::Passes {
                    size: batch.expected_size,
                    passes: batch.passes,
                    retained: batch.retained,
                });
            }
        }
        frame.deferred_seqs.push(deferred);
        Ok(seq)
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
        frame.work = Some(FrameWork::Clear(color));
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
        let work = frame
            .work
            .ok_or_else(|| Failure::new("Invalid", "empty frame"))?;
        self.pending = Some(PendingFrame {
            work,
            deferred_seqs: frame.deferred_seqs,
        });
        Ok(true)
    }

    pub fn presented(&mut self) {
        if mem::take(&mut self.retry) {
            self.push_input(Event::Redraw);
        }
    }
}

fn outdated() -> Failure {
    Failure::new("Outdated", "the window changed while recording a frame")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pending_clear(state: &State) -> Option<wgpu::Color> {
        match &state.pending {
            Some(PendingFrame {
                work: FrameWork::Clear(color),
                ..
            }) => Some(*color),
            _ => None,
        }
    }

    fn dummy_batch(device_id: i64, frame_id: i64, size: (u32, u32)) -> FramePassBatch {
        FramePassBatch {
            device_id,
            frame_id,
            expected_size: size,
            passes: vec![clear_pass(wgpu::Color::RED)],
            retained: Vec::new(),
        }
    }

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
        assert_eq!(pending_clear(&state), Some(wgpu::Color::BLUE));
        state.pending = None;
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
        assert_eq!(pending_clear(&state), Some(wgpu::Color::BLUE));
        state.visibility(true, Some(true), (800, 500));
        assert!(state.minimized());
        assert_eq!(state.acquire().expect_err("hidden").reason, "Timeout");
        state.visibility(false, Some(false), (800, 500));
        assert!(!state.minimized());
        assert!(state.pending.is_none());
        assert!(state.acquire().is_ok());
    }

    #[test]
    fn frame_passes_complete_deferred_seqs_across_present_discard_abandon_resize_and_close() {
        let mut state = State::new(8);
        state.resize((800, 500));
        state.surface_format = Some(wgpu::TextureFormat::Bgra8UnormSrgb);

        // 1. Present: deferred seq stays incomplete while pending, completes on release.
        let id = state.acquire().expect("frame");
        let (seq, probe) = DeferredSeq::test_pair();
        state
            .record_passes(1, dummy_batch(1, id, (800, 500)), || Ok(seq))
            .expect("record");
        assert!(!probe.is_complete());
        assert!(state.finish(id, true).expect("present"));
        assert!(!probe.is_complete());
        let pending = state.pending.take().expect("pending");
        assert!(matches!(
            pending.work,
            FrameWork::Passes {
                size: (800, 500),
                ref passes,
                ..
            } if passes.len() == 1
        ));
        assert!(!probe.is_complete());
        drop(pending);
        assert!(probe.is_complete());

        // 2. Discard completes deferred seq without staging pending work.
        let id = state.acquire().expect("frame");
        let (seq, probe) = DeferredSeq::test_pair();
        state
            .record_passes(1, dummy_batch(1, id, (800, 500)), || Ok(seq))
            .expect("record");
        assert!(!state.finish(id, false).expect("discard"));
        assert!(state.pending.is_none());
        assert!(probe.is_complete());

        // 3. Abandon completes deferred seq.
        let id = state.acquire().expect("frame");
        let (seq, probe) = DeferredSeq::test_pair();
        state
            .record_passes(1, dummy_batch(1, id, (800, 500)), || Ok(seq))
            .expect("record");
        state.abandon(id);
        assert!(probe.is_complete());

        // 4. Resize drops pending frame and completes deferred seq; stale frame rejects Outdated.
        let id = state.acquire().expect("frame");
        let (seq1, probe1) = DeferredSeq::test_pair();
        let (seq2, probe2) = DeferredSeq::test_pair();
        state
            .record_passes(1, dummy_batch(1, id, (800, 500)), || Ok(seq1))
            .expect("record 1");
        state
            .record_passes(1, dummy_batch(1, id, (800, 500)), || Ok(seq2))
            .expect("record 2");
        assert!(state.finish(id, true).expect("present"));
        state.resize((640, 480));
        assert!(state.pending.is_none());
        assert!(probe1.is_complete());
        assert!(probe2.is_complete());

        // 5. Close completes deferred seq of an active unpresented frame.
        let id = state.acquire().expect("frame");
        let (seq, probe) = DeferredSeq::test_pair();
        state
            .record_passes(1, dummy_batch(1, id, (640, 480)), || Ok(seq))
            .expect("record");
        state.close();
        assert!(probe.is_complete());
    }

    #[test]
    fn frame_passes_reject_wrong_device_outdated_epoch_or_size_without_reserving_seq() {
        let mut state = State::new(4);
        state.resize((800, 500));
        state.surface_format = Some(wgpu::TextureFormat::Bgra8UnormSrgb);
        let id = state.acquire().expect("frame");

        let mut called = false;
        let err = state
            .record_passes(1, dummy_batch(2, id, (800, 500)), || {
                called = true;
                Ok(DeferredSeq::test_pair().0)
            })
            .expect_err("wrong device");
        assert_eq!(err.reason, "Invalid");
        assert!(!called);

        let err = state
            .record_passes(1, dummy_batch(1, id, (640, 480)), || {
                called = true;
                Ok(DeferredSeq::test_pair().0)
            })
            .expect_err("wrong size");
        assert_eq!(err.reason, "Outdated");
        assert!(!called);

        state.resize((640, 480));
        let err = state
            .record_passes(1, dummy_batch(1, id, (640, 480)), || {
                called = true;
                Ok(DeferredSeq::test_pair().0)
            })
            .expect_err("outdated epoch");
        assert_eq!(err.reason, "Outdated");
        assert!(!called);
    }
}
