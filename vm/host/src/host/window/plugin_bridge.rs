//! [`PluginWindowBridge`] handle backed by a live [`SessionWindow`].

use flick_vm_core::{PluginInputEvent, PluginWindowBridge, PluginWindowSize};

use super::input::Event;
use super::{Shared, driver, values};

#[derive(Debug)]
pub(super) struct WindowPluginHandle {
    pub(super) id: i64,
    pub(super) state: Shared,
    pub(super) driver: driver::Connection,
}

impl PluginWindowBridge for WindowPluginHandle {
    fn window_id(&self) -> i64 {
        self.id
    }

    fn is_ready(&self) -> Result<bool, String> {
        let state = self.state.lock();
        state.check().map_err(|f| f.message)?;
        Ok(state.ready)
    }

    fn size(&self) -> Result<PluginWindowSize, String> {
        let state = self.state.lock();
        state.check().map_err(|f| f.message)?;
        Ok(PluginWindowSize {
            width: state.size.0,
            height: state.size.1,
        })
    }

    fn surface_format(&self) -> Result<Option<String>, String> {
        let state = self.state.lock();
        state.check().map_err(|f| f.message)?;
        match state.surface_format {
            Some(fmt) => values::texture_format_tag(fmt)
                .map(|tag| Some(tag.to_owned()))
                .map_err(|f| f.message),
            None => Ok(None),
        }
    }

    fn request_redraw(&self) -> Result<(), String> {
        {
            let mut state = self.state.lock();
            state.check().map_err(|f| f.message)?;
            state.push_input(Event::Redraw);
        }
        self.driver.notify().map_err(|f| f.message)
    }

    fn poll_input_event(&self) -> Result<Option<PluginInputEvent>, String> {
        let mut state = self.state.lock();
        state.check().map_err(|f| f.message)?;
        Ok(state.input.pop().map(map_event))
    }
}

fn map_event(event: Event) -> PluginInputEvent {
    match event {
        Event::KeyDown(key, repeat) => PluginInputEvent::KeyDown { key, repeat },
        Event::KeyUp(key) => PluginInputEvent::KeyUp(key),
        Event::PointerMove(x, y) => PluginInputEvent::PointerMove { x, y },
        Event::PointerDown(button) => PluginInputEvent::PointerDown(button),
        Event::PointerUp(button) => PluginInputEvent::PointerUp(button),
        Event::Resized(width, height) => PluginInputEvent::Resized { width, height },
        Event::ScaleChanged(scale) => PluginInputEvent::ScaleChanged(scale),
        Event::CloseRequested => PluginInputEvent::CloseRequested,
        Event::Redraw => PluginInputEvent::Redraw,
        Event::Overflow { keys, buttons } => PluginInputEvent::Overflow { keys, buttons },
    }
}
