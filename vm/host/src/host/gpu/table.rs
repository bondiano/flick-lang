//! Per-device GPU resource table, entries, and persistent vs. staging byte
//! accounting.

use std::collections::BTreeMap;
use std::mem;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::{Arc, OnceLock};
use std::time::Instant;

use super::Failure;
use super::values::{BufferMeta, FormatSpec, TextureMeta};

pub(super) const MAX_RESOURCES_PER_DEVICE: usize = 4096;

#[derive(Debug)]
pub(super) struct BufferEntry {
    pub(super) buffer: wgpu::Buffer,
    pub(super) size: u64,
    pub(super) usage: wgpu::BufferUsages,
    pub(super) mapped: bool,
}

impl BufferEntry {
    pub(super) const fn meta(&self) -> BufferMeta {
        BufferMeta {
            size: self.size,
            usage: self.usage,
            mapped: self.mapped,
        }
    }
}

#[derive(Debug)]
pub(super) struct TextureEntry {
    pub(super) texture: wgpu::Texture,
    #[expect(
        dead_code,
        reason = "default texture view retained for upcoming render pass binding"
    )]
    pub(super) default_view: wgpu::TextureView,
    pub(super) width: u32,
    pub(super) height: u32,
    pub(super) mip_level_count: u32,
    pub(super) format: FormatSpec,
    pub(super) usage: wgpu::TextureUsages,
    pub(super) bytes: u64,
}

impl TextureEntry {
    pub(super) const fn meta(&self) -> TextureMeta {
        TextureMeta {
            width: self.width,
            height: self.height,
            mip_level_count: self.mip_level_count,
            format: self.format,
            usage: self.usage,
        }
    }
}

#[derive(Debug)]
pub(super) struct TextureViewEntry {
    #[expect(
        dead_code,
        reason = "texture view retained for upcoming render pass binding"
    )]
    pub(super) view: wgpu::TextureView,
    pub(super) texture_id: i64,
}

#[derive(Debug)]
pub(super) struct SamplerEntry {
    #[expect(
        dead_code,
        reason = "sampler retained for upcoming render pass binding"
    )]
    pub(super) sampler: wgpu::Sampler,
}

#[derive(Debug)]
pub(super) enum ReadbackKind {
    Empty,
    StagingBuffer {
        staging: wgpu::Buffer,
        size: u64,
    },
    StagingTexture {
        staging: wgpu::Buffer,
        staging_size: u64,
        height: u32,
        unpadded_bpr: u32,
        padded_bpr: u32,
    },
    MappedBuffer {
        buffer_id: i64,
        map_start: u64,
        map_end: u64,
        slice_offset: usize,
        size: usize,
    },
}

#[derive(Debug)]
pub(super) struct ReadbackEntry {
    pub(super) kind: ReadbackKind,
    pub(super) signal: Arc<OnceLock<Result<(), wgpu::BufferAsyncError>>>,
    pub(super) deadline: Instant,
}

impl ReadbackEntry {
    pub(super) const fn staging_bytes(&self) -> u64 {
        match &self.kind {
            ReadbackKind::StagingBuffer { size, .. } => *size,
            ReadbackKind::StagingTexture { staging_size, .. } => *staging_size,
            ReadbackKind::Empty | ReadbackKind::MappedBuffer { .. } => 0,
        }
    }
}

#[derive(Debug, Default)]
pub(super) struct DeviceResources {
    pub(super) buffers: BTreeMap<i64, BufferEntry>,
    pub(super) textures: BTreeMap<i64, TextureEntry>,
    pub(super) texture_views: BTreeMap<i64, TextureViewEntry>,
    pub(super) samplers: BTreeMap<i64, SamplerEntry>,
    pub(super) readbacks: BTreeMap<i64, ReadbackEntry>,
    persistent_bytes: u64,
    staging_bytes: u64,
    #[cfg(test)]
    test_persistent_handles: usize,
    #[cfg(test)]
    test_staging_handles: usize,
}

impl DeviceResources {
    pub(super) fn live_handle_count(&self) -> usize {
        let count = self.buffers.len()
            + self.textures.len()
            + self.texture_views.len()
            + self.samplers.len()
            + self.readbacks.len();
        #[cfg(test)]
        let count = count + self.test_persistent_handles + self.test_staging_handles;
        count
    }

    pub(super) fn summarize(&self, out: &mut Vec<(String, String, String)>) {
        for id in self.buffers.keys() {
            out.push((
                format!("gpu-buffer#{id}"),
                "Vm.Graphics.Buffer".to_owned(),
                "a live GPU buffer cannot be serialized".to_owned(),
            ));
        }
        for id in self.textures.keys() {
            out.push((
                format!("gpu-texture#{id}"),
                "Vm.Graphics.Texture".to_owned(),
                "a live GPU texture cannot be serialized".to_owned(),
            ));
        }
        for id in self.texture_views.keys() {
            out.push((
                format!("gpu-texture-view#{id}"),
                "Vm.Graphics.TextureView".to_owned(),
                "a live GPU texture view cannot be serialized".to_owned(),
            ));
        }
        for id in self.samplers.keys() {
            out.push((
                format!("gpu-sampler#{id}"),
                "Vm.Graphics.Sampler".to_owned(),
                "a live GPU sampler cannot be serialized".to_owned(),
            ));
        }
        for id in self.readbacks.keys() {
            out.push((
                format!("gpu-readback#{id}"),
                "Vm.Graphics.Readback".to_owned(),
                "a pending GPU readback cannot be serialized".to_owned(),
            ));
        }
    }

    #[cfg(test)]
    pub(super) const fn persistent_bytes(&self) -> u64 {
        self.persistent_bytes
    }

    #[cfg(test)]
    pub(super) const fn staging_bytes(&self) -> u64 {
        self.staging_bytes
    }

    pub(super) const fn total_bytes(&self) -> u64 {
        self.persistent_bytes.saturating_add(self.staging_bytes)
    }

    pub(super) fn check_handle_capacity(&self) -> Result<(), Failure> {
        if self.live_handle_count() >= MAX_RESOURCES_PER_DEVICE {
            return Err(Failure::new(
                "OutOfMemory",
                "device graphics resource handle limit reached",
            ));
        }
        Ok(())
    }

    pub(super) fn insert_buffer(&mut self, id: i64, entry: BufferEntry) {
        self.persistent_bytes = self.persistent_bytes.saturating_add(entry.size);
        self.buffers.insert(id, entry);
    }

    pub(super) fn remove_buffer(&mut self, id: i64) -> Option<BufferEntry> {
        let entry = self.buffers.remove(&id)?;
        self.persistent_bytes = self.persistent_bytes.saturating_sub(entry.size);
        self.readbacks.retain(|_, rb| {
            !matches!(rb.kind, ReadbackKind::MappedBuffer { buffer_id, .. } if buffer_id == id)
        });
        if entry.mapped {
            let _ = catch_unwind(AssertUnwindSafe(|| entry.buffer.unmap()));
        }
        Some(entry)
    }

    pub(super) fn insert_texture(&mut self, id: i64, entry: TextureEntry) {
        self.persistent_bytes = self.persistent_bytes.saturating_add(entry.bytes);
        self.textures.insert(id, entry);
    }

    pub(super) fn remove_texture(&mut self, id: i64) -> Option<TextureEntry> {
        let entry = self.textures.remove(&id)?;
        self.persistent_bytes = self.persistent_bytes.saturating_sub(entry.bytes);
        self.texture_views.retain(|_, view| view.texture_id != id);
        Some(entry)
    }

    pub(super) fn insert_texture_view(&mut self, id: i64, entry: TextureViewEntry) {
        self.texture_views.insert(id, entry);
    }

    pub(super) fn remove_texture_view(&mut self, id: i64) {
        self.texture_views.remove(&id);
    }

    pub(super) fn insert_sampler(&mut self, id: i64, entry: SamplerEntry) {
        self.samplers.insert(id, entry);
    }

    pub(super) fn remove_sampler(&mut self, id: i64) {
        self.samplers.remove(&id);
    }

    pub(super) fn insert_readback(&mut self, id: i64, entry: ReadbackEntry) {
        self.staging_bytes = self.staging_bytes.saturating_add(entry.staging_bytes());
        self.readbacks.insert(id, entry);
    }

    pub(super) fn remove_readback(&mut self, id: i64) -> Option<ReadbackEntry> {
        let entry = self.readbacks.remove(&id)?;
        self.staging_bytes = self.staging_bytes.saturating_sub(entry.staging_bytes());
        Some(entry)
    }

    pub(super) fn release_readback_entry(&mut self, entry: ReadbackEntry) {
        match entry.kind {
            ReadbackKind::Empty => {}
            ReadbackKind::StagingBuffer { staging, .. }
            | ReadbackKind::StagingTexture { staging, .. } => {
                let _ = catch_unwind(AssertUnwindSafe(|| staging.unmap()));
            }
            ReadbackKind::MappedBuffer { buffer_id, .. } => {
                if let Some(buf) = self.buffers.get_mut(&buffer_id) {
                    buf.mapped = false;
                    let _ = catch_unwind(AssertUnwindSafe(|| buf.buffer.unmap()));
                }
            }
        }
    }

    pub(super) fn drain_on_close(&mut self) -> u64 {
        let staging = self.staging_bytes;
        let readbacks = mem::take(&mut self.readbacks);
        for (_, entry) in readbacks {
            self.release_readback_entry(entry);
        }
        self.texture_views.clear();
        self.samplers.clear();
        self.textures.clear();
        self.buffers.clear();
        self.persistent_bytes = 0;
        self.staging_bytes = 0;
        #[cfg(test)]
        {
            self.test_persistent_handles = 0;
            self.test_staging_handles = 0;
        }
        staging
    }

    #[cfg(test)]
    pub(super) fn test_reserve_persistent(&mut self, bytes: u64) {
        self.persistent_bytes = self.persistent_bytes.saturating_add(bytes);
        self.test_persistent_handles += 1;
    }

    #[cfg(test)]
    pub(super) fn test_release_persistent(&mut self, bytes: u64) {
        self.persistent_bytes = self.persistent_bytes.saturating_sub(bytes);
        self.test_persistent_handles = self.test_persistent_handles.saturating_sub(1);
    }

    #[cfg(test)]
    pub(super) fn test_reserve_staging(&mut self, bytes: u64) {
        self.staging_bytes = self.staging_bytes.saturating_add(bytes);
        self.test_staging_handles += 1;
    }

    #[cfg(test)]
    pub(super) fn test_release_staging(&mut self, bytes: u64) {
        self.staging_bytes = self.staging_bytes.saturating_sub(bytes);
        self.test_staging_handles = self.test_staging_handles.saturating_sub(1);
    }
}
