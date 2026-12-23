//! Pure/fallback host service responses (`graphics_error` and `run_service_pure`)
//! when native OS host services are unavailable or built without a feature.

use flick_core::ir::Lit;
use flick_core::ir::memory::HostServiceIntrinsic;
use flick_vm_core::{Error, Heap, Value};

use super::sqlite_error;

/// Shared wire representation of a typed GPU, window or input failure.
pub fn graphics_error(heap: &mut Heap, reason: &str, message: &str) -> Result<Value, Error> {
    let reason = heap.construct(&format!("Vm.Graphics.Core.Reason.{reason}"), vec![])?;
    let message = match heap.literal(&Lit::String(message.to_owned())) {
        Ok(value) => value,
        Err(error) => {
            heap.drop_value(reason)?;
            return Err(error);
        }
    };
    let failure =
        heap.allocate_record(vec![("message".into(), message), ("reason".into(), reason)]);
    let error = heap.construct(
        "Vm.Graphics.Core.GraphicsError.GraphicsError",
        vec![failure],
    )?;
    heap.construct("Prelude.Result.Err", vec![error])
}

/// Pure fallback for [`HostServiceIntrinsic`] when native host services are absent.
pub fn run_service_pure(heap: &mut Heap, op: HostServiceIntrinsic) -> Result<Value, Error> {
    use HostServiceIntrinsic as H;
    match op {
        H::GraphicsClose
        | H::GraphicsBufferDestroy
        | H::GraphicsTextureDestroy
        | H::GraphicsTextureViewDestroy
        | H::GraphicsSamplerDestroy
        | H::GraphicsReadbackCancel
        | H::GraphicsShaderModuleDestroy
        | H::GraphicsBindGroupLayoutDestroy
        | H::GraphicsPipelineLayoutDestroy
        | H::GraphicsBindGroupDestroy
        | H::GraphicsRenderPipelineDestroy
        | H::WindowClose
        | H::WindowAbandon
        | H::HostWait
        | H::HostWaitReady => return Ok(Value::Unit),
        H::GraphicsOpen
        | H::GraphicsReady
        | H::GraphicsInfo
        | H::GraphicsQueue
        | H::GraphicsBufferCreate
        | H::GraphicsBufferWrite
        | H::GraphicsBufferCopy
        | H::GraphicsBufferRead
        | H::GraphicsTextureCreate
        | H::GraphicsTextureWrite
        | H::GraphicsTextureRead
        | H::GraphicsBufferToTexture
        | H::GraphicsTextureToBuffer
        | H::GraphicsTextureViewCreate
        | H::GraphicsSamplerCreate
        | H::GraphicsReadbackPoll
        | H::GraphicsShaderModuleCreate
        | H::GraphicsBindGroupLayoutCreate
        | H::GraphicsPipelineLayoutCreate
        | H::GraphicsBindGroupCreate
        | H::GraphicsRenderPipelineCreate
        | H::GraphicsQueueSubmit
        | H::GraphicsSubmissionPoll
        | H::GraphicsQueueLastSubmission => {
            return graphics_error(heap, "Unavailable", "this host has no graphics service");
        }
        H::GraphicsClear
        | H::WindowOpen
        | H::WindowReady
        | H::WindowSurfaceFormat
        | H::WindowAcquire
        | H::WindowFinish
        | H::InputPoll => {
            return graphics_error(heap, "Unavailable", "this host has no window service");
        }
        _ => {}
    }
    if matches!(
        op,
        HostServiceIntrinsic::SqliteOpen
            | HostServiceIntrinsic::SqliteClose
            | HostServiceIntrinsic::SqliteQuery
            | HostServiceIntrinsic::SqliteExecute
    ) {
        return if op == HostServiceIntrinsic::SqliteOpen {
            sqlite_error::unavailable(heap, sqlite_error::NOT_BUILT)
        } else {
            Err(Error::UnsupportedOperation(
                "SQLite requires building flick-vm with the `sqlite` feature",
            ))
        };
    }
    Err(Error::UnsupportedOperation(
        "host filesystem and process services require native-host",
    ))
}
