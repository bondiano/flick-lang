//! Host-service operation dispatch for `flick:vm/Graphics`.

use flick_core::ir::memory::HostServiceIntrinsic;
use flick_vm_core::{Error, Heap, Value};
use flick_vm_stdlib::{HostMode, VmHooks};

use super::super::error_map::ok;
use super::super::graphics_error;
use super::values::{CopyDirection, descriptor};
use super::{
    DEVICE, Devices, QUEUE, commands, device_id, pipelines, readback, render_failure, resources,
    stats, transfers, wait,
};

pub(in crate::host) fn run(
    heap: &mut Heap,
    op: HostServiceIntrinsic,
    args: &[Value],
    hooks: &mut dyn VmHooks,
) -> Result<Value, Error> {
    if hooks.host_mode() == HostMode::Deterministic {
        if wait::is_destroy_op(op) {
            return Ok(Value::Unit);
        }
        return graphics_error(heap, "Unavailable", "deterministic host has no GPU");
    }
    let table = super::super::table_mut(hooks)
        .ok_or(Error::UnsupportedOperation("graphics host is unavailable"))?;
    let devices = &mut table.gpu;
    devices.stats.record_transition();
    #[cfg(feature = "window")]
    let window = table.window.as_ref();
    let result = dispatch(
        heap,
        devices,
        #[cfg(feature = "window")]
        window,
        op,
        args,
    );
    devices
        .stats
        .update_peaks(devices.live_handle_count(), devices.allocated_gpu_bytes());
    result
}

fn dispatch(
    heap: &mut Heap,
    devices: &mut Devices,
    #[cfg(feature = "window")] window: Option<&super::super::window::SessionWindow>,
    op: HostServiceIntrinsic,
    args: &[Value],
) -> Result<Value, Error> {
    use HostServiceIntrinsic as H;
    match op {
        H::GraphicsOpen => {
            let id = match descriptor(heap, &args[0]).and_then(|limits| devices.open(limits)) {
                Ok(id) => id,
                Err(error) => return render_failure(heap, error),
            };
            let result = heap
                .construct(DEVICE, vec![Value::Int64(id)])
                .and_then(|value| ok(heap, value));
            if result.is_err() {
                devices.close(id);
            }
            return result;
        }
        H::GraphicsBufferDestroy => return resources::destroy_buffer(heap, devices, &args[0]),
        H::GraphicsTextureDestroy => return resources::destroy_texture(heap, devices, &args[0]),
        H::GraphicsTextureViewDestroy => {
            return resources::destroy_texture_view(heap, devices, &args[0]);
        }
        H::GraphicsSamplerDestroy => return resources::destroy_sampler(heap, devices, &args[0]),
        H::GraphicsReadbackPoll => return readback::poll_readback(heap, devices, &args[0]),
        H::GraphicsReadbackCancel => return readback::cancel_readback(heap, devices, &args[0]),
        _ => {
            if let Some(res) = pipelines::try_run_destroy(heap, devices, op, &args[0]) {
                return res;
            }
            if let Some(res) = commands::try_run(
                heap,
                devices,
                #[cfg(feature = "window")]
                window,
                op,
                args,
            ) {
                return res;
            }
        }
    }
    let id = match device_id(heap, &args[0]) {
        Ok(id) => id,
        Err(error) if op == H::GraphicsClose => return Err(error),
        Err(_) => return graphics_error(heap, "Invalid", "expected a graphics device"),
    };
    match op {
        H::GraphicsClose => {
            devices.close(id);
            Ok(Value::Unit)
        }
        H::GraphicsReady => match devices.finish_open(id) {
            Ok(ready) => ok(heap, Value::Bool(ready)),
            Err(error) => render_failure(heap, error),
        },
        H::GraphicsInfo => match devices.get(id) {
            Ok(gpu) => {
                let value = stats::device_info_value(heap, gpu)?;
                ok(heap, value)
            }
            Err(error) => render_failure(heap, error),
        },
        H::GraphicsQueue => match devices.get(id) {
            Ok(_) => {
                let value = heap.construct(QUEUE, vec![Value::Int64(id)])?;
                ok(heap, value)
            }
            Err(error) => render_failure(heap, error),
        },
        H::GraphicsBufferCreate => resources::create_buffer(heap, devices, id, &args[1]),
        H::GraphicsBufferWrite => transfers::write_buffer(heap, devices, id, args),
        H::GraphicsBufferCopy => transfers::copy_buffer(heap, devices, id, args),
        H::GraphicsBufferRead => readback::start_read_buffer(heap, devices, id, args),
        H::GraphicsTextureCreate => resources::create_texture(heap, devices, id, &args[1]),
        H::GraphicsTextureWrite => transfers::write_texture(heap, devices, id, args),
        H::GraphicsTextureRead => readback::start_read_texture(heap, devices, id, args),
        H::GraphicsBufferToTexture => {
            transfers::copy_buffer_texture(heap, devices, id, CopyDirection::BufferToTexture, args)
        }
        H::GraphicsTextureToBuffer => {
            transfers::copy_buffer_texture(heap, devices, id, CopyDirection::TextureToBuffer, args)
        }
        H::GraphicsTextureViewCreate => {
            resources::create_texture_view(heap, devices, id, &args[1], &args[2])
        }
        H::GraphicsSamplerCreate => resources::create_sampler(heap, devices, id, &args[1]),
        _ => pipelines::try_run_device_op(heap, devices, id, op, args)
            .unwrap_or(Err(Error::UnsupportedOperation("invalid GPU operation"))),
    }
}
