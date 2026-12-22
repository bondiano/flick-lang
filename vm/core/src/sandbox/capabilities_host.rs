//! Host primitive, host service, effect, and foreign-call capability
//! classification shared by static link-time scanning and dynamic dispatch.

use flick_core::ir::memory::{ForeignCallSpec, HostPrimitive, HostServiceIntrinsic};

use super::capabilities::{Capability, CapabilitySet};

/// Classifies a [`HostPrimitive`] into its required [`Capability`] and binding name.
///
/// Console primitives (`StdoutWrite`, `StderrLine`) return `None` (always allowed).
#[must_use]
pub const fn required_capability_for_host_primitive(
    primitive: HostPrimitive,
) -> Option<(Capability, &'static str)> {
    match primitive {
        HostPrimitive::StdoutWrite | HostPrimitive::StderrLine => None,
        HostPrimitive::Env => Some((Capability::Env, "Host.Environment.env")),
        HostPrimitive::Vars => Some((Capability::Env, "Host.Environment.vars")),
        HostPrimitive::Args => Some((Capability::Env, "Host.Arguments.args")),
        HostPrimitive::CurrentTimeMillis => {
            Some((Capability::Clock, "Host.Clock.current_time_millis"))
        }
        HostPrimitive::CurrentTimeNanos => {
            Some((Capability::Clock, "Host.Clock.current_time_nanos"))
        }
        HostPrimitive::MonotonicTimeNanos => {
            Some((Capability::Clock, "Host.Clock.monotonic_time_nanos"))
        }
        HostPrimitive::RandomNext => Some((Capability::Random, "Host.Random.next")),
        HostPrimitive::ProcessSpawn => Some((Capability::Process, "Host.Process.spawn")),
    }
}

/// Classifies a native [`HostServiceIntrinsic`] into its required [`Capability`]
/// and human-readable binding name.
#[must_use]
pub fn required_capability_for_host_service(
    op: HostServiceIntrinsic,
) -> Option<(Capability, String)> {
    use HostServiceIntrinsic as H;
    if let Some((capability, binding)) = graphics_host_binding(op) {
        return Some((capability, binding.into()));
    }
    match op {
        H::ProcessMake
        | H::ProcessSetCwd
        | H::ProcessSetEnv
        | H::ProcessPrefix
        | H::ProcessPipeTo
        | H::ProcessSetStdin
        | H::ProcessInheritOutput
        | H::ProcessSpawn
        | H::ProcessClose
        | H::ProcessPid
        | H::ProcessWait
        | H::ProcessIsRunning
        | H::ProcessKill
        | H::ProcessKillWith
        | H::ProcessReadStdout
        | H::ProcessReadStderr
        | H::ProcessOutputString
        | H::ProcessOutputLines => Some((Capability::Process, format!("ChildProcess.{op:?}"))),
        H::FileOpen | H::FileClose | H::FileReadHandle | H::FileRead | H::FileWrite => {
            Some((Capability::Fs, format!("File.{op:?}")))
        }
        H::HttpBind | H::HttpClose | H::HttpAccept | H::HttpRespond | H::HttpHandler => {
            Some((Capability::Net, format!("Http.Server.{op:?}")))
        }
        // a SQLite database file needs `fs`, which the open checks itself
        // so that a connection in memory needs nothing
        H::HttpRouteMatch | H::SqliteOpen | H::SqliteClose | H::SqliteQuery | H::SqliteExecute => {
            None
        }
        _ => Some((Capability::Fs, format!("FileSystem.{op:?}"))),
    }
}

/// Public Flick binding responsible for each native graphics call. Polls
/// and presentation checks need no allocation unless permission is denied.
#[must_use]
pub const fn graphics_host_binding(op: HostServiceIntrinsic) -> Option<(Capability, &'static str)> {
    use HostServiceIntrinsic as H;
    Some(match op {
        H::GraphicsOpen | H::GraphicsReady | H::GraphicsClose => {
            (Capability::Graphics, "Vm.Graphics.open_device")
        }
        H::GraphicsInfo => (Capability::Graphics, "Vm.Graphics.info"),
        H::GraphicsQueue => (Capability::Graphics, "Vm.Graphics.queue"),
        H::GraphicsClear => (Capability::Graphics, "Vm.Graphics.clear"),
        H::GraphicsBufferCreate | H::GraphicsBufferDestroy => {
            (Capability::Graphics, "Vm.Graphics.create_buffer")
        }
        H::GraphicsBufferWrite => (Capability::Graphics, "Vm.Graphics.write_buffer"),
        H::GraphicsBufferCopy => (Capability::Graphics, "Vm.Graphics.copy_buffer"),
        H::GraphicsBufferRead | H::GraphicsReadbackPoll | H::GraphicsReadbackCancel => {
            (Capability::Graphics, "Vm.Graphics.read_buffer")
        }
        H::GraphicsTextureCreate | H::GraphicsTextureDestroy => {
            (Capability::Graphics, "Vm.Graphics.create_texture")
        }
        H::GraphicsTextureWrite => (Capability::Graphics, "Vm.Graphics.write_texture"),
        H::GraphicsTextureRead => (Capability::Graphics, "Vm.Graphics.read_texture"),
        H::GraphicsBufferToTexture => (Capability::Graphics, "Vm.Graphics.copy_buffer_to_texture"),
        H::GraphicsTextureToBuffer => (Capability::Graphics, "Vm.Graphics.copy_texture_to_buffer"),
        H::GraphicsTextureViewCreate | H::GraphicsTextureViewDestroy => {
            (Capability::Graphics, "Vm.Graphics.create_texture_view")
        }
        H::GraphicsSamplerCreate | H::GraphicsSamplerDestroy => {
            (Capability::Graphics, "Vm.Graphics.create_sampler")
        }
        H::GraphicsShaderModuleCreate | H::GraphicsShaderModuleDestroy => {
            (Capability::Graphics, "Vm.Graphics.create_shader_module")
        }
        H::GraphicsBindGroupLayoutCreate | H::GraphicsBindGroupLayoutDestroy => {
            (Capability::Graphics, "Vm.Graphics.create_bind_group_layout")
        }
        H::GraphicsPipelineLayoutCreate | H::GraphicsPipelineLayoutDestroy => {
            (Capability::Graphics, "Vm.Graphics.create_pipeline_layout")
        }
        H::GraphicsBindGroupCreate | H::GraphicsBindGroupDestroy => {
            (Capability::Graphics, "Vm.Graphics.create_bind_group")
        }
        H::GraphicsRenderPipelineCreate | H::GraphicsRenderPipelineDestroy => {
            (Capability::Graphics, "Vm.Graphics.create_render_pipeline")
        }
        H::GraphicsQueueSubmit => (Capability::Graphics, "Vm.Graphics.submit"),
        H::GraphicsSubmissionPoll => (Capability::Graphics, "Vm.Graphics.submission_done"),
        H::GraphicsQueueLastSubmission => (Capability::Graphics, "Vm.Graphics.latest_submission"),
        H::WindowOpen | H::WindowReady | H::WindowClose => {
            (Capability::Window, "Vm.Window.open_window")
        }
        H::WindowSurfaceFormat => (Capability::Window, "Vm.Window.surface_format"),
        H::WindowAcquire | H::WindowFinish | H::WindowAbandon => {
            (Capability::Window, "Vm.Window.with_frame")
        }
        H::InputPoll => (Capability::Input, "Vm.Input.poll"),
        _ => return None,
    })
}

/// Operations which also access the GPU through a window.
#[must_use]
pub const fn window_requires_graphics(op: HostServiceIntrinsic) -> bool {
    use HostServiceIntrinsic as H;
    matches!(
        op,
        H::WindowOpen
            | H::WindowReady
            | H::WindowSurfaceFormat
            | H::WindowAcquire
            | H::WindowFinish
            | H::WindowAbandon
    )
}

/// Check the same grants at link time and at the point of host dispatch.
#[must_use]
pub fn missing_host_service_capability(
    op: HostServiceIntrinsic,
    capabilities: CapabilitySet,
) -> Option<(Capability, String)> {
    if let Some((cap, binding)) = graphics_host_binding(op) {
        if !capabilities.contains(cap) {
            return Some((cap, binding.into()));
        }
        if window_requires_graphics(op) && !capabilities.contains(Capability::Graphics) {
            return Some((Capability::Graphics, binding.into()));
        }
        return None;
    }
    required_capability_for_host_service(op).filter(|(cap, _)| !capabilities.contains(*cap))
}

/// Classifies an effect/service `Perform { effect, op }` into a required
/// [`Capability`], returning `None` for pure effects and `Host.Console`.
#[must_use]
pub fn required_capability_for_effect(effect: &str, op: &str) -> Option<(Capability, String)> {
    if is_console_effect(effect) {
        return None;
    }
    let cap = classify_effect_name(effect)?;
    Some((cap, format!("{effect}.{op}")))
}

fn is_console_effect(effect: &str) -> bool {
    matches!(effect, "Host.Console" | "Console" | "Stdio.Stdio" | "Stdio")
}

pub(super) fn classify_effect_name(effect: &str) -> Option<Capability> {
    if matches!(
        effect,
        "File.FileSystem"
            | "FileSystem.FileSystem"
            | "Host.File"
            | "Host.FileSystem"
            | "File"
            | "FileSystem"
            | "Platform.FileSystem"
    ) || effect.starts_with("File.")
        || effect.starts_with("FileSystem.")
        || effect.starts_with("Host.File.")
        || effect.starts_with("Host.FileSystem.")
    {
        return Some(Capability::Fs);
    }
    if matches!(
        effect,
        "Net"
            | "Host.Net"
            | "Http"
            | "Http.Server"
            | "Http.Client"
            | "Http.HttpClient"
            | "Http.Platform.HttpPlatform"
            | "HttpServer"
            | "HttpClient"
            | "HttpPlatform"
            | "Rpc.Server"
            | "Tcp"
            | "Udp"
            | "Socket"
            | "Listener"
            | "Net.Listener"
            | "Net.Tcp"
            | "Net.Udp"
            | "Net.Socket"
            | "Net.Dns"
            | "WebSocket"
    ) || effect.starts_with("Net.")
        || effect.starts_with("Host.Net.")
        || effect.starts_with("Http.")
        || effect.starts_with("Socket.")
        || effect.starts_with("Tcp.")
        || effect.starts_with("Udp.")
        || effect.starts_with("Rpc.Server")
    {
        return Some(Capability::Net);
    }
    if matches!(
        effect,
        "Host.Process" | "Process" | "ChildProcess" | "Platform.CommandExecutor"
    ) || effect.starts_with("Host.Process.")
        || effect.starts_with("ChildProcess.")
    {
        return Some(Capability::Process);
    }
    if matches!(
        effect,
        "Host.Environment" | "Host.Arguments" | "Environment" | "Arguments"
    ) {
        return Some(Capability::Env);
    }
    if matches!(effect, "Host.Clock" | "Clock") {
        return Some(Capability::Clock);
    }
    if matches!(effect, "Host.Random" | "Random") {
        return Some(Capability::Random);
    }
    if matches!(
        effect,
        "Plugin" | "Plugins" | "Host.Plugin" | "Host.Plugins"
    ) || effect.starts_with("Plugin.")
        || effect.starts_with("Plugins.")
        || effect.starts_with("Host.Plugin.")
        || effect.starts_with("Host.Plugins.")
    {
        return Some(Capability::Plugins);
    }
    None
}

/// Returns `true` when `from` names an embedder-provided host module
/// (`"host"` or `"host:<namespace>"`).
///
/// Embedder host bindings are authorized explicitly by host callback
/// registration rather than [`Capability::Ffi`] (which gates `dlopen` native
/// C libraries and `HostBridge`).
#[must_use]
pub fn is_embed_host_module(from: Option<&str>) -> bool {
    from.is_some_and(|module| module == "host" || module.starts_with("host:"))
}

/// Classifies a bridged [`ForeignCallSpec`] into its required [`Capability`]
/// and human-readable binding name, or `None` for embedder-registered
/// `"host"` / `"host:..."` bindings.
///
/// Domain-specific host modules (e.g. `node:net`, `node:http`, `node:fs`,
/// `node:child_process`) require their specific capability so granting only
/// `net` allows linking a network listener; arbitrary foreign bindings require
/// [`Capability::Ffi`].
#[must_use]
pub fn required_capability_for_foreign_call(
    spec: &ForeignCallSpec,
) -> Option<(Capability, String)> {
    let binding = if spec.module.is_empty() {
        spec.name.clone()
    } else {
        format!("{}.{}", spec.module, spec.name)
    };
    if spec.has_native_abi() {
        return Some((Capability::Ffi, binding));
    }
    if is_embed_host_module(spec.from.as_deref()) {
        return None;
    }
    let from = spec.from.as_deref().unwrap_or("");
    let cap = if is_net_foreign(from, &spec.module, &spec.name) {
        Capability::Net
    } else if is_fs_foreign(from, &spec.module) {
        Capability::Fs
    } else if is_process_foreign(from, &spec.module) {
        Capability::Process
    } else if is_plugin_foreign(from, &spec.module) {
        Capability::Plugins
    } else {
        Capability::Ffi
    };
    Some((cap, binding))
}

fn is_net_foreign(from: &str, module: &str, name: &str) -> bool {
    matches!(
        from,
        "node:net"
            | "net"
            | "node:http"
            | "http"
            | "node:https"
            | "https"
            | "node:http2"
            | "http2"
            | "node:tls"
            | "tls"
            | "node:dgram"
            | "dgram"
            | "node:dns"
            | "dns"
    ) || from.contains("/http")
        || from.contains("/net")
        || module == "Net"
        || module.starts_with("Net.")
        || module == "Http"
        || module.starts_with("Http.")
        || module == "Rpc.Server"
        || name == "createServer"
        || name == "listen"
}

fn is_fs_foreign(from: &str, module: &str) -> bool {
    matches!(from, "node:fs" | "fs" | "node:fs/promises" | "fs/promises")
        || module == "File"
        || module.starts_with("File.")
        || module == "FileSystem"
        || module.starts_with("FileSystem.")
}

fn is_process_foreign(from: &str, module: &str) -> bool {
    matches!(from, "node:child_process" | "child_process")
        || module == "ChildProcess"
        || module.starts_with("ChildProcess.")
}

fn is_plugin_foreign(from: &str, module: &str) -> bool {
    from.contains("plugin")
        || module == "Plugin"
        || module.starts_with("Plugin.")
        || module == "Plugins"
        || module.starts_with("Plugins.")
}
