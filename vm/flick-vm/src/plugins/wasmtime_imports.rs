//! Capability-gated Wasmtime host imports for `flick:vm-plugin@0.2.0`
//! (clock, cooperative tasks, window, input, graphics and native documents).

use std::sync::Arc;

use flick_vm_core::plugins_host::{DOCUMENT_CAPABILITIES, PluginHostBridge, PluginInputEvent};
use flick_vm_core::sandbox::{Capability, CapabilitySet};
use flick_wasmtime_host::MemoryLimits;
use wasmtime::Engine;
use wasmtime::component::{Component, HasSelf, Linker};

use super::PluginError;
use super::document::Documents;
use super::wasmtime_host::{INTERFACE_VERSION, wit};

use wit::flick::vm_plugin::{
    host_clock, host_document, host_graphics, host_input, host_tasks, host_window, types,
};

/// Per-instance Wasmtime store data holding memory limits and the active VM
/// session's [`PluginHostBridge`] while a VM run is executing.
pub(super) struct PluginStoreState {
    pub(super) limits: MemoryLimits,
    pub(super) bridge: Option<Arc<dyn PluginHostBridge>>,
    pub(super) documents: Documents,
}

impl PluginStoreState {
    pub(super) const fn new(limits: MemoryLimits) -> Self {
        Self {
            limits,
            bridge: None,
            documents: Documents::new(),
        }
    }

    fn bridge(&self) -> Option<&Arc<dyn PluginHostBridge>> {
        self.bridge.as_ref()
    }
}

/// Validates every import of `component` against `capabilities`, links only
/// the permitted `flick:vm-plugin@0.2.0` host interfaces that `component`
/// actually imports, and returns the exact [`CapabilitySet`] required by this
/// component.
pub(super) fn check_and_link_imports(
    plugin: &str,
    engine: &Engine,
    component: &Component,
    capabilities: CapabilitySet,
    linker: &mut Linker<PluginStoreState>,
) -> Result<CapabilitySet, PluginError> {
    let world = |reason: String| PluginError::World {
        plugin: plugin.to_owned(),
        reason,
    };
    let types_iface = format!("flick:vm-plugin/types@{INTERFACE_VERSION}");
    let clock_iface = format!("flick:vm-plugin/host-clock@{INTERFACE_VERSION}");
    let tasks_iface = format!("flick:vm-plugin/host-tasks@{INTERFACE_VERSION}");
    let window_iface = format!("flick:vm-plugin/host-window@{INTERFACE_VERSION}");
    let input_iface = format!("flick:vm-plugin/host-input@{INTERFACE_VERSION}");
    let graphics_iface = format!("flick:vm-plugin/host-graphics@{INTERFACE_VERSION}");
    let document_iface = format!("flick:vm-plugin/host-document@{INTERFACE_VERSION}");

    let mut required = CapabilitySet::pure().allow(Capability::Plugins);
    let ty = component.component_type();
    for (import, _) in ty.imports(engine) {
        if import == types_iface {
            linker
                .instance(&types_iface)
                .map_err(|e| world(format!("{e:#}")))?;
        } else if import == clock_iface {
            require_cap(plugin, import, Capability::Clock, capabilities)?;
            required = required.allow(Capability::Clock);
            host_clock::add_to_linker::<_, HasSelf<_>>(linker, |s| s)
                .map_err(|e| world(format!("{e:#}")))?;
        } else if import == tasks_iface {
            require_cap(plugin, import, Capability::Plugins, capabilities)?;
            host_tasks::add_to_linker::<_, HasSelf<_>>(linker, |s| s)
                .map_err(|e| world(format!("{e:#}")))?;
        } else if import == document_iface {
            for cap in DOCUMENT_CAPABILITIES {
                require_cap(plugin, import, cap, capabilities)?;
                required = required.allow(cap);
            }
            host_document::add_to_linker::<_, HasSelf<_>>(linker, |s| s)
                .map_err(|e| world(format!("{e:#}")))?;
        } else if import == window_iface {
            require_cap(plugin, import, Capability::Window, capabilities)?;
            required = required.allow(Capability::Window);
            host_window::add_to_linker::<_, HasSelf<_>>(linker, |s| s)
                .map_err(|e| world(format!("{e:#}")))?;
        } else if import == input_iface {
            require_cap(plugin, import, Capability::Input, capabilities)?;
            required = required.allow(Capability::Input);
            host_input::add_to_linker::<_, HasSelf<_>>(linker, |s| s)
                .map_err(|e| world(format!("{e:#}")))?;
        } else if import == graphics_iface {
            require_cap(plugin, import, Capability::Graphics, capabilities)?;
            required = required.allow(Capability::Graphics);
            host_graphics::add_to_linker::<_, HasSelf<_>>(linker, |s| s)
                .map_err(|e| world(format!("{e:#}")))?;
        } else {
            return Err(PluginError::Import {
                plugin: plugin.to_owned(),
                import: import.to_owned(),
            });
        }
    }
    Ok(required)
}

fn require_cap(
    plugin: &str,
    import: &str,
    capability: Capability,
    granted: CapabilitySet,
) -> Result<(), PluginError> {
    if granted.contains(capability) {
        Ok(())
    } else {
        Err(PluginError::ImportDenied {
            plugin: plugin.to_owned(),
            import: import.to_owned(),
            capability,
        })
    }
}

fn no_session() -> String {
    "no active VM session host bridge".to_owned()
}

impl host_clock::Host for PluginStoreState {
    fn monotonic_nanos(&mut self) -> u64 {
        self.bridge().map_or(0, |b| b.monotonic_nanos())
    }

    fn wall_millis(&mut self) -> i64 {
        self.bridge().map_or(0, |b| b.wall_millis())
    }
}

impl host_tasks::Host for PluginStoreState {
    fn alloc_key(&mut self) -> u64 {
        self.bridge().map_or(0, |b| b.alloc_task_key())
    }

    fn wake_key(&mut self, key: u64) {
        if let Some(b) = self.bridge() {
            b.wake_task_key(key);
        }
    }

    fn key_version(&mut self, key: u64) -> u64 {
        self.bridge().map_or(0, |b| b.task_key_version(key))
    }

    fn park_on_key(
        &mut self,
        key: u64,
        seen_version: u64,
        deadline_ns: Option<u64>,
    ) -> Option<u64> {
        self.bridge()?
            .park_on_task_key(key, seen_version, deadline_ns)
    }

    fn park_until(&mut self, deadline_ns: u64) -> u64 {
        self.bridge().map_or(0, |b| b.park_until(deadline_ns))
    }

    fn cancel_key_task(&mut self, task_id: u64) {
        if let Some(b) = self.bridge() {
            b.cancel_task_wait(task_id);
        }
    }
}

impl host_window::Host for PluginStoreState {
    fn active_window(&mut self) -> Option<i64> {
        self.bridge()?.active_window()
    }

    fn is_ready(&mut self, window_id: i64) -> Result<bool, String> {
        self.bridge()
            .ok_or_else(no_session)?
            .window_is_ready(window_id)
    }

    fn size(&mut self, window_id: i64) -> Result<types::WindowSize, String> {
        let size = self
            .bridge()
            .ok_or_else(no_session)?
            .window_size(window_id)?;
        Ok(types::WindowSize {
            width: size.width,
            height: size.height,
        })
    }

    fn surface_format(&mut self, window_id: i64) -> Result<Option<String>, String> {
        self.bridge()
            .ok_or_else(no_session)?
            .window_surface_format(window_id)
    }

    fn request_redraw(&mut self, window_id: i64) -> Result<(), String> {
        self.bridge()
            .ok_or_else(no_session)?
            .window_request_redraw(window_id)
    }

    fn ready_version(&mut self, window_id: i64) -> u64 {
        self.bridge()
            .map_or(0, |b| b.window_ready_version(window_id))
    }

    fn park_until_ready(
        &mut self,
        window_id: i64,
        seen_version: u64,
        deadline_ns: Option<u64>,
    ) -> Option<u64> {
        self.bridge()?
            .park_until_window_ready(window_id, seen_version, deadline_ns)
    }
}

impl host_input::Host for PluginStoreState {
    fn poll_event(&mut self, window_id: i64) -> Result<Option<types::InputEvent>, String> {
        let event = self
            .bridge()
            .ok_or_else(no_session)?
            .poll_input_event(window_id)?;
        Ok(event.map(to_wit_input_event))
    }

    fn input_version(&mut self, window_id: i64) -> u64 {
        self.bridge().map_or(0, |b| b.input_version(window_id))
    }

    fn park_until_input(
        &mut self,
        window_id: i64,
        seen_version: u64,
        deadline_ns: Option<u64>,
    ) -> Option<u64> {
        self.bridge()?
            .park_until_input(window_id, seen_version, deadline_ns)
    }
}

impl host_graphics::Host for PluginStoreState {
    fn active_devices(&mut self) -> Vec<i64> {
        self.bridge()
            .map_or_else(Vec::new, |b| b.active_gpu_devices())
    }

    fn submission_version(&mut self, device_id: i64, seq: u64) -> u64 {
        self.bridge()
            .map_or(0, |b| b.gpu_submission_version(device_id, seq))
    }

    fn park_until_submission(
        &mut self,
        device_id: i64,
        seq: u64,
        seen_version: u64,
        deadline_ns: Option<u64>,
    ) -> Option<u64> {
        self.bridge()?
            .park_until_gpu_submission(device_id, seq, seen_version, deadline_ns)
    }
}

fn to_wit_input_event(event: PluginInputEvent) -> types::InputEvent {
    match event {
        PluginInputEvent::KeyDown { key, repeat } => types::InputEvent::KeyDown((key, repeat)),
        PluginInputEvent::KeyUp(key) => types::InputEvent::KeyUp(key),
        PluginInputEvent::PointerMove { x, y } => types::InputEvent::PointerMove((x, y)),
        PluginInputEvent::PointerDown(button) => types::InputEvent::PointerDown(button),
        PluginInputEvent::PointerUp(button) => types::InputEvent::PointerUp(button),
        PluginInputEvent::Resized { width, height } => types::InputEvent::Resized((width, height)),
        PluginInputEvent::ScaleChanged(scale) => types::InputEvent::ScaleChanged(scale),
        PluginInputEvent::CloseRequested => types::InputEvent::CloseRequested,
        PluginInputEvent::Redraw => types::InputEvent::Redraw,
        PluginInputEvent::Overflow { keys, buttons } => {
            types::InputEvent::Overflow((keys, buttons))
        }
    }
}
