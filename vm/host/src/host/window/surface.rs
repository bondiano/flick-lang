//! All surface operations happen on the event-loop thread. A texture is
//! acquired only for committed frame work and dropped before any reconfigure.
use std::mem;
use std::sync::Arc;

use winit::dpi::PhysicalSize;
use winit::event_loop::ActiveEventLoop;
use winit::window::Window;

use super::gpu::Gpu;
use super::gpu::frame_pass::encode_resolved_passes;
use super::state::FrameWork;
use super::{Config, Failure, Shared};

pub(super) struct Viewport {
    pub window: Arc<Window>,
    pub state: Shared,
    pub gpu: Gpu,
    pub retry: bool,
    surface: wgpu::Surface<'static>,
    pub configured: bool,
    recovering: bool,
    displayed: Option<FrameWork>,
}

fn surface(gpu: &Gpu, window: &Arc<Window>) -> Result<wgpu::Surface<'static>, Failure> {
    gpu.checked(|| gpu.instance.create_surface(Arc::clone(window)))?
        .map_err(|why| Failure::new("Unavailable", why.to_string()))
}

impl Viewport {
    pub fn create(
        events: &ActiveEventLoop,
        config: Config,
        gpu: Gpu,
        state: Shared,
    ) -> Result<Self, Failure> {
        let attributes = Window::default_attributes()
            .with_title(config.title)
            .with_inner_size(PhysicalSize::<u32>::from(config.size));
        let window = Arc::new(
            events
                .create_window(attributes)
                .map_err(|why| Failure::new("Unavailable", why.to_string()))?,
        );
        let surface = surface(&gpu, &window)?;
        let mut view = Self {
            window,
            state,
            gpu,
            surface,
            configured: false,
            recovering: false,
            retry: false,
            displayed: None,
        };
        let size = view.window.inner_size();
        view.resize(size);
        if size.width > 0 && size.height > 0 {
            view.configure()?;
        } else if let Some(config) = view.surface.get_default_config(&view.gpu.adapter, 1, 1) {
            view.state.lock().surface_format = Some(config.format);
        }
        Ok(view)
    }

    pub fn resize(&mut self, size: PhysicalSize<u32>) {
        let new_size: (u32, u32) = size.into();
        self.configured = false;
        self.retry = false;
        self.recovering = false;
        if matches!(
            self.displayed,
            Some(FrameWork::Passes { size: old, .. }) if old != new_size
        ) {
            self.displayed = None;
        }
        self.state.lock().resize(new_size);
        if size.width > 0 && size.height > 0 {
            self.window.request_redraw();
        }
    }

    fn configure(&mut self) -> Result<(), Failure> {
        let (width, height) = self.state.lock().size;
        if width == 0 || height == 0 {
            return Ok(());
        }
        if width.max(height) > self.gpu.device.limits().max_texture_dimension_2d {
            return Err(Failure::new(
                "Unsupported",
                "window exceeds device texture limits",
            ));
        }
        let config = self
            .surface
            .get_default_config(&self.gpu.adapter, width, height)
            .ok_or_else(|| Failure::new("Unsupported", "adapter cannot present to this window"))?;
        self.gpu
            .checked(|| self.surface.configure(&self.gpu.device, &config))?;
        self.state.lock().surface_format = Some(config.format);
        self.configured = true;
        Ok(())
    }

    pub fn redraw(&mut self) -> Result<(), Failure> {
        self.retry = false;
        let (work, presenting) = {
            let state = self.state.lock();
            if state.minimized() || state.closed || state.failure.is_some() {
                return Ok(());
            }
            match &state.pending {
                Some(pending) => (pending.work.clone(), true),
                None => match &self.displayed {
                    Some(work) => (work.clone(), false),
                    None => return Ok(()),
                },
            }
        };
        if !self.configured {
            self.configure()?;
        }
        let output = self.gpu.checked(|| self.surface.get_current_texture())?;
        let texture = match output {
            Ok(texture) => texture,
            Err(wgpu::SurfaceError::Timeout) => {
                self.retry = true;
                return Ok(());
            }
            Err(error @ (wgpu::SurfaceError::Lost | wgpu::SurfaceError::Outdated)) => {
                if self.recovering {
                    return Err(Failure::new("Lost", "surface recovery failed twice"));
                }
                if error == wgpu::SurfaceError::Lost {
                    self.surface = surface(&self.gpu, &self.window)?;
                }
                self.resize(self.window.inner_size());
                self.recovering = true;
                return Ok(());
            }
            Err(wgpu::SurfaceError::OutOfMemory) => {
                return Err(Failure::new(
                    "OutOfMemory",
                    "cannot allocate a window frame",
                ));
            }
            Err(wgpu::SurfaceError::Other) => {
                return Err(Failure::new("Lost", "cannot acquire the window surface"));
            }
        };
        if let FrameWork::Passes { size, .. } = &work
            && (texture.texture.width(), texture.texture.height()) != *size
        {
            drop(texture);
            self.resize(self.window.inner_size());
            return Ok(());
        }
        self.configured = !texture.suboptimal;
        let command = self
            .gpu
            .checked(|| encode(&self.gpu.device, &texture.texture, &work))?;
        let retained = match &work {
            FrameWork::Clear(_) => Vec::new(),
            FrameWork::Passes { retained, .. } => retained.clone(),
        };
        let submit_result = self.gpu.submit_with_done(command, retained, || {
            if presenting {
                self.state
                    .lock()
                    .pending
                    .as_mut()
                    .map_or_default(|pending| mem::take(&mut pending.deferred_seqs))
            } else {
                Vec::new()
            }
        });
        if let Err(failure) = submit_result {
            if failure.reason == "Timeout" {
                self.retry = true;
                return Ok(());
            }
            return Err(failure);
        }
        self.window.pre_present_notify();
        self.gpu.checked(|| texture.present())?;
        self.recovering = false;
        self.displayed = Some(work);
        let mut state = self.state.lock();
        if presenting {
            state.pending = None;
            state.presented();
        }
        Ok(())
    }
}

fn encode(device: &wgpu::Device, texture: &wgpu::Texture, work: &FrameWork) -> wgpu::CommandBuffer {
    let view = texture.create_view(&wgpu::TextureViewDescriptor::default());
    match work {
        FrameWork::Clear(color) => {
            let mut encoder =
                device.create_command_encoder(&wgpu::CommandEncoderDescriptor::default());
            {
                let _pass = encoder.begin_render_pass(&wgpu::RenderPassDescriptor {
                    label: Some("Vm.Graphics.clear"),
                    color_attachments: &[Some(wgpu::RenderPassColorAttachment {
                        view: &view,
                        depth_slice: None,
                        resolve_target: None,
                        ops: wgpu::Operations {
                            load: wgpu::LoadOp::Clear(*color),
                            store: wgpu::StoreOp::Store,
                        },
                    })],
                    ..Default::default()
                });
            }
            encoder.finish()
        }
        FrameWork::Passes { passes, .. } => encode_resolved_passes(device, &view, passes),
    }
}
