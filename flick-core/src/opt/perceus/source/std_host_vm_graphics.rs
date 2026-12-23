//! Native Rust VM lowering and intrinsic name resolution for `Vm.Graphics`,
//! `Vm.Window`, and `Vm.Input` (`packages/vm-host`).

use flick_ir::memory::HostServiceIntrinsic;

use super::Expr;
use super::expr_builder::ExprBuilder;
use super::std_host_vm::{fallible_1, fallible_2, fallible_3, fallible_4, finalizer_1};
use super::std_schema_rt::rt;

/// Graphics finalizers return Unit directly. Other graphics operations
/// can raise `GraphicsError`.
pub(super) fn graphics_foreign(
    b: &ExprBuilder,
    from: &str,
    bind: &str,
    stages: usize,
) -> Option<Expr> {
    Some(match (from, bind, stages) {
        ("flick:vm/Graphics", "ready", 1) => fallible_1(b, "HostService.GraphicsReady"),
        ("flick:vm/Graphics", "open", 1) => fallible_1(b, "HostService.GraphicsOpen"),
        ("flick:vm/Graphics", "close", 1) => b.lam(
            &["h"],
            b.app(rt(b, "HostService.GraphicsClose"), b.loc("h")),
        ),
        ("flick:vm/Graphics", "info", 1) => fallible_1(b, "HostService.GraphicsInfo"),
        ("flick:vm/Graphics", "queue", 1) => fallible_1(b, "HostService.GraphicsQueue"),
        ("flick:vm/Graphics", "clear", 2) => fallible_2(b, "HostService.GraphicsClear"),
        ("flick:vm/Graphics", "buffer_create", 2) => {
            fallible_2(b, "HostService.GraphicsBufferCreate")
        }
        ("flick:vm/Graphics", "buffer_destroy", 1) => {
            finalizer_1(b, "HostService.GraphicsBufferDestroy")
        }
        ("flick:vm/Graphics", "buffer_write", 4) => {
            fallible_4(b, "HostService.GraphicsBufferWrite")
        }
        ("flick:vm/Graphics", "buffer_copy", 4) => fallible_4(b, "HostService.GraphicsBufferCopy"),
        ("flick:vm/Graphics", "buffer_read", 3) => fallible_3(b, "HostService.GraphicsBufferRead"),
        ("flick:vm/Graphics", "texture_create", 2) => {
            fallible_2(b, "HostService.GraphicsTextureCreate")
        }
        ("flick:vm/Graphics", "texture_destroy", 1) => {
            finalizer_1(b, "HostService.GraphicsTextureDestroy")
        }
        ("flick:vm/Graphics", "texture_write", 4) => {
            fallible_4(b, "HostService.GraphicsTextureWrite")
        }
        ("flick:vm/Graphics", "texture_read", 3) => {
            fallible_3(b, "HostService.GraphicsTextureRead")
        }
        ("flick:vm/Graphics", "copy_buffer_to_texture", 4) => {
            fallible_4(b, "HostService.GraphicsBufferToTexture")
        }
        ("flick:vm/Graphics", "copy_texture_to_buffer", 4) => {
            fallible_4(b, "HostService.GraphicsTextureToBuffer")
        }
        ("flick:vm/Graphics", "texture_view_create", 3) => {
            fallible_3(b, "HostService.GraphicsTextureViewCreate")
        }
        ("flick:vm/Graphics", "texture_view_destroy", 1) => {
            finalizer_1(b, "HostService.GraphicsTextureViewDestroy")
        }
        ("flick:vm/Graphics", "sampler_create", 2) => {
            fallible_2(b, "HostService.GraphicsSamplerCreate")
        }
        ("flick:vm/Graphics", "sampler_destroy", 1) => {
            finalizer_1(b, "HostService.GraphicsSamplerDestroy")
        }
        ("flick:vm/Graphics", "readback_poll", 1) => {
            fallible_1(b, "HostService.GraphicsReadbackPoll")
        }
        ("flick:vm/Graphics", "readback_cancel", 1) => {
            finalizer_1(b, "HostService.GraphicsReadbackCancel")
        }
        ("flick:vm/Window" | "flick:vm/Input" | "flick:vm/Host", _, _) => {
            return window_input_foreign(b, from, bind, stages);
        }
        _ => return graphics_pipeline_foreign(b, from, bind, stages),
    })
}

fn graphics_pipeline_foreign(
    b: &ExprBuilder,
    from: &str,
    bind: &str,
    stages: usize,
) -> Option<Expr> {
    if from != "flick:vm/Graphics" {
        return None;
    }
    Some(match (bind, stages) {
        ("shader_module_create", 2) => fallible_2(b, "HostService.GraphicsShaderModuleCreate"),
        ("shader_module_destroy", 1) => finalizer_1(b, "HostService.GraphicsShaderModuleDestroy"),
        ("bind_group_layout_create", 2) => {
            fallible_2(b, "HostService.GraphicsBindGroupLayoutCreate")
        }
        ("bind_group_layout_destroy", 1) => {
            finalizer_1(b, "HostService.GraphicsBindGroupLayoutDestroy")
        }
        ("pipeline_layout_create", 2) => fallible_2(b, "HostService.GraphicsPipelineLayoutCreate"),
        ("pipeline_layout_destroy", 1) => {
            finalizer_1(b, "HostService.GraphicsPipelineLayoutDestroy")
        }
        ("bind_group_create", 2) => fallible_2(b, "HostService.GraphicsBindGroupCreate"),
        ("bind_group_destroy", 1) => finalizer_1(b, "HostService.GraphicsBindGroupDestroy"),
        ("render_pipeline_create", 2) => fallible_2(b, "HostService.GraphicsRenderPipelineCreate"),
        ("render_pipeline_destroy", 1) => {
            finalizer_1(b, "HostService.GraphicsRenderPipelineDestroy")
        }
        ("queue_submit", 2) => fallible_2(b, "HostService.GraphicsQueueSubmit"),
        ("submission_poll", 1) => fallible_1(b, "HostService.GraphicsSubmissionPoll"),
        ("queue_last_submission", 1) => fallible_1(b, "HostService.GraphicsQueueLastSubmission"),
        _ => return None,
    })
}

fn window_input_foreign(b: &ExprBuilder, from: &str, bind: &str, stages: usize) -> Option<Expr> {
    Some(match (from, bind, stages) {
        ("flick:vm/Window", "ready", 1) => fallible_1(b, "HostService.WindowReady"),
        ("flick:vm/Window", "open", 2) => fallible_2(b, "HostService.WindowOpen"),
        ("flick:vm/Window", "close", 1) => {
            b.lam(&["h"], b.app(rt(b, "HostService.WindowClose"), b.loc("h")))
        }
        ("flick:vm/Window", "surface_format", 1) => {
            fallible_1(b, "HostService.WindowSurfaceFormat")
        }
        ("flick:vm/Window", "acquire", 1) => fallible_1(b, "HostService.WindowAcquire"),
        ("flick:vm/Window", "finish", 2) => fallible_2(b, "HostService.WindowFinish"),
        ("flick:vm/Window", "abandon", 1) => b.lam(
            &["h"],
            b.app(rt(b, "HostService.WindowAbandon"), b.loc("h")),
        ),
        ("flick:vm/Input", "poll", 1) => fallible_1(b, "HostService.InputPoll"),
        ("flick:vm/Host", "wait", 1) => finalizer_1(b, "HostService.HostWait"),
        ("flick:vm/Host", "wait_ready", 1) => finalizer_1(b, "HostService.HostWaitReady"),
        _ => return None,
    })
}

pub(super) fn graphics_intrinsic_by_name(name: &str) -> Option<HostServiceIntrinsic> {
    use HostServiceIntrinsic as H;
    Some(match name {
        "GraphicsReady" => H::GraphicsReady,
        "GraphicsOpen" => H::GraphicsOpen,
        "GraphicsClose" => H::GraphicsClose,
        "GraphicsInfo" => H::GraphicsInfo,
        "GraphicsQueue" => H::GraphicsQueue,
        "GraphicsClear" => H::GraphicsClear,
        "GraphicsBufferCreate" => H::GraphicsBufferCreate,
        "GraphicsBufferDestroy" => H::GraphicsBufferDestroy,
        "GraphicsBufferWrite" => H::GraphicsBufferWrite,
        "GraphicsBufferCopy" => H::GraphicsBufferCopy,
        "GraphicsBufferRead" => H::GraphicsBufferRead,
        "GraphicsTextureCreate" => H::GraphicsTextureCreate,
        "GraphicsTextureDestroy" => H::GraphicsTextureDestroy,
        "GraphicsTextureWrite" => H::GraphicsTextureWrite,
        "GraphicsTextureRead" => H::GraphicsTextureRead,
        "GraphicsBufferToTexture" => H::GraphicsBufferToTexture,
        "GraphicsTextureToBuffer" => H::GraphicsTextureToBuffer,
        "GraphicsTextureViewCreate" => H::GraphicsTextureViewCreate,
        "GraphicsTextureViewDestroy" => H::GraphicsTextureViewDestroy,
        "GraphicsSamplerCreate" => H::GraphicsSamplerCreate,
        "GraphicsSamplerDestroy" => H::GraphicsSamplerDestroy,
        "GraphicsReadbackPoll" => H::GraphicsReadbackPoll,
        "GraphicsReadbackCancel" => H::GraphicsReadbackCancel,
        "GraphicsShaderModuleCreate" => H::GraphicsShaderModuleCreate,
        "GraphicsShaderModuleDestroy" => H::GraphicsShaderModuleDestroy,
        "GraphicsBindGroupLayoutCreate" => H::GraphicsBindGroupLayoutCreate,
        "GraphicsBindGroupLayoutDestroy" => H::GraphicsBindGroupLayoutDestroy,
        "GraphicsPipelineLayoutCreate" => H::GraphicsPipelineLayoutCreate,
        "GraphicsPipelineLayoutDestroy" => H::GraphicsPipelineLayoutDestroy,
        "GraphicsBindGroupCreate" => H::GraphicsBindGroupCreate,
        "GraphicsBindGroupDestroy" => H::GraphicsBindGroupDestroy,
        "GraphicsRenderPipelineCreate" => H::GraphicsRenderPipelineCreate,
        "GraphicsRenderPipelineDestroy" => H::GraphicsRenderPipelineDestroy,
        "GraphicsQueueSubmit" => H::GraphicsQueueSubmit,
        "GraphicsSubmissionPoll" => H::GraphicsSubmissionPoll,
        "GraphicsQueueLastSubmission" => H::GraphicsQueueLastSubmission,
        "WindowOpen" => H::WindowOpen,
        "WindowReady" => H::WindowReady,
        "WindowClose" => H::WindowClose,
        "WindowSurfaceFormat" => H::WindowSurfaceFormat,
        "WindowAcquire" => H::WindowAcquire,
        "WindowFinish" => H::WindowFinish,
        "WindowAbandon" => H::WindowAbandon,
        "InputPoll" => H::InputPoll,
        "HostWait" => H::HostWait,
        "HostWaitReady" => H::HostWaitReady,
        _ => return None,
    })
}
