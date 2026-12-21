//! Texture, texture-view, sampler, and buffer-texture copy simulation for `SimGpu`.

use flick_vm_core::{Error, Heap, Value};
use flick_vm_stdlib::host::error_format::record_field;
use flick_vm_stdlib::host::graphics_error;

use super::{
    BUF_COPY_DST, BUF_COPY_SRC, ROW_ALIGN, SimGpu, SimReadback, SimTexture, handle1, handle2,
    int_field, list_items, non_neg, ok,
};

const TEX_COPY_SRC: u32 = 1 << 0;
const TEX_COPY_DST: u32 = 1 << 1;
const TEX_BINDING: u32 = 1 << 2;
const TEX_RENDER: u32 = 1 << 3;

#[derive(Clone, Copy)]
struct Region {
    mip: usize,
    x: usize,
    y: usize,
    width: usize,
    height: usize,
}

#[derive(Clone, Copy)]
struct Transfer {
    region: Region,
    offset: usize,
    bpr: usize,
}

impl SimGpu {
    pub(super) fn create_texture(
        &mut self,
        heap: &mut Heap,
        dev: &Value,
        desc: &Value,
    ) -> Result<Value, Error> {
        let dev_id = handle1(heap, dev, "$vm_gpu_device")?;
        if !self.devices.contains_key(&dev_id) {
            return graphics_error(heap, "Closed", "closed device");
        }
        let (Some(width), Some(height), Some(mips)) = (
            non_neg(int_field(heap, desc, "width")?),
            non_neg(int_field(heap, desc, "height")?),
            non_neg(int_field(heap, desc, "mip_level_count")?),
        ) else {
            return graphics_error(heap, "Invalid", "invalid texture dimensions");
        };
        if width == 0 || height == 0 || mips == 0 || width > 8192 || height > 8192 {
            return graphics_error(heap, "Invalid", "invalid texture dimensions");
        }
        let max_mips = width.max(height).bit_width() as usize;
        if mips > max_mips {
            return graphics_error(heap, "Invalid", "mip_level_count too large");
        }
        let (bpp, copyable) = match heap.tag(record_field(heap, desc, "format")?)? {
            "Vm.Graphics.Core.TextureFormat.Rgba8Unorm"
            | "Vm.Graphics.Core.TextureFormat.Rgba8UnormSrgb"
            | "Vm.Graphics.Core.TextureFormat.Bgra8Unorm"
            | "Vm.Graphics.Core.TextureFormat.Bgra8UnormSrgb" => (4, true),
            "Vm.Graphics.Core.TextureFormat.R8Unorm" => (1, true),
            "Vm.Graphics.Core.TextureFormat.Depth24Plus" => (4, false),
            _ => return graphics_error(heap, "Unsupported", "unknown format"),
        };
        let mut usage = 0_u32;
        for item in list_items(heap, record_field(heap, desc, "usage")?)? {
            usage |= match heap.tag(item)? {
                "Vm.Graphics.Core.TextureUsage.TextureCopySrc" => TEX_COPY_SRC,
                "Vm.Graphics.Core.TextureUsage.TextureCopyDst" => TEX_COPY_DST,
                "Vm.Graphics.Core.TextureUsage.TextureBinding" => TEX_BINDING,
                "Vm.Graphics.Core.TextureUsage.RenderAttachment" => TEX_RENDER,
                _ => return graphics_error(heap, "Invalid", "unknown texture usage"),
            };
        }
        if usage == 0 {
            return graphics_error(heap, "Invalid", "empty texture usage");
        }
        if !copyable && (usage & (TEX_COPY_SRC | TEX_COPY_DST)) != 0 {
            return graphics_error(heap, "Unsupported", "depth texture cannot be copied");
        }
        let mut levels = Vec::with_capacity(mips);
        let mut bytes: u64 = 0;
        for mip in 0..mips {
            let mw = (width >> mip).max(1);
            let mh = (height >> mip).max(1);
            let lvl = mw * mh * bpp;
            bytes += lvl as u64;
            levels.push(vec![0; lvl]);
        }
        if !self.check_budget(bytes) {
            return graphics_error(heap, "OutOfMemory", "texture budget exhausted");
        }
        let id = self.alloc_id();
        self.persistent += bytes;
        self.textures.insert(
            id,
            SimTexture {
                device: dev_id,
                width,
                height,
                mips,
                bpp,
                copyable,
                usage,
                bytes,
                levels,
            },
        );
        let handle = heap.construct(
            "$vm_gpu_texture",
            vec![Value::Int64(dev_id), Value::Int64(id)],
        )?;
        ok(heap, handle)
    }

    pub(super) fn write_texture(
        &mut self,
        heap: &mut Heap,
        args: &[Value],
    ) -> Result<Value, Error> {
        let dev_id = handle1(heap, &args[0], "$vm_gpu_device")?;
        if !self.devices.contains_key(&dev_id) {
            return graphics_error(heap, "Closed", "closed device");
        }
        let (owner, id) = handle2(heap, &args[1], "$vm_gpu_texture")?;
        if owner != dev_id {
            return graphics_error(heap, "Invalid", "wrong device");
        }
        let Some(xfer) = parse_transfer(heap, &args[2])? else {
            return graphics_error(heap, "Invalid", "negative transfer field");
        };
        let bytes = heap.bytes(&args[3])?.to_vec();
        let Some(tex) = self.textures.get_mut(&id) else {
            return graphics_error(heap, "Closed", "destroyed texture");
        };
        if !tex.copyable {
            return graphics_error(heap, "Unsupported", "depth format not writable");
        }
        if (tex.usage & TEX_COPY_DST) == 0 {
            return graphics_error(heap, "Invalid", "texture lacks TextureCopyDst");
        }
        let reg = xfer.region;
        if reg.mip >= tex.mips {
            return graphics_error(heap, "Invalid", "mip_level oob");
        }
        let mw = (tex.width >> reg.mip).max(1);
        let mh = (tex.height >> reg.mip).max(1);
        if reg.x + reg.width > mw || reg.y + reg.height > mh {
            return graphics_error(heap, "Invalid", "region oob");
        }
        if reg.width == 0 || reg.height == 0 {
            return if xfer.offset > bytes.len() {
                graphics_error(heap, "Invalid", "offset oob")
            } else {
                ok(heap, Value::Unit)
            };
        }
        let row_bytes = reg.width * tex.bpp;
        if xfer.bpr < row_bytes
            || xfer.offset + xfer.bpr * (reg.height - 1) + row_bytes > bytes.len()
        {
            return graphics_error(heap, "Invalid", "invalid row layout or short bytes");
        }
        let level = &mut tex.levels[reg.mip];
        for row in 0..reg.height {
            let src_start = xfer.offset + row * xfer.bpr;
            let dst_start = ((reg.y + row) * mw + reg.x) * tex.bpp;
            level[dst_start..dst_start + row_bytes]
                .copy_from_slice(&bytes[src_start..src_start + row_bytes]);
        }
        ok(heap, Value::Unit)
    }

    pub(super) fn read_texture(&mut self, heap: &mut Heap, args: &[Value]) -> Result<Value, Error> {
        let dev_id = handle1(heap, &args[0], "$vm_gpu_device")?;
        if !self.devices.contains_key(&dev_id) {
            return graphics_error(heap, "Closed", "closed device");
        }
        let (owner, id) = handle2(heap, &args[1], "$vm_gpu_texture")?;
        if owner != dev_id {
            return graphics_error(heap, "Invalid", "wrong device");
        }
        let Some(reg) = parse_region(heap, &args[2])? else {
            return graphics_error(heap, "Invalid", "negative region field");
        };
        let (out, staging) = {
            let Some(tex) = self.textures.get(&id) else {
                return graphics_error(heap, "Closed", "destroyed texture");
            };
            if !tex.copyable {
                return graphics_error(heap, "Unsupported", "depth format not readable");
            }
            if (tex.usage & TEX_COPY_SRC) == 0 {
                return graphics_error(heap, "Invalid", "texture lacks TextureCopySrc");
            }
            if reg.mip >= tex.mips {
                return graphics_error(heap, "Invalid", "mip_level oob");
            }
            let mw = (tex.width >> reg.mip).max(1);
            let mh = (tex.height >> reg.mip).max(1);
            if reg.x + reg.width > mw || reg.y + reg.height > mh {
                return graphics_error(heap, "Invalid", "region oob");
            }
            if reg.width == 0 || reg.height == 0 {
                (Vec::new(), 0_u64)
            } else {
                let row_bytes = reg.width * tex.bpp;
                let padded = row_bytes.div_ceil(ROW_ALIGN) * ROW_ALIGN;
                let staging = (padded * reg.height) as u64;
                let mut out = Vec::with_capacity(row_bytes * reg.height);
                let level = &tex.levels[reg.mip];
                for row in 0..reg.height {
                    let src = ((reg.y + row) * mw + reg.x) * tex.bpp;
                    out.extend_from_slice(&level[src..src + row_bytes]);
                }
                (out, staging)
            }
        };
        if !self.check_budget(staging) {
            return graphics_error(heap, "OutOfMemory", "staging budget exhausted");
        }
        let rb_id = self.alloc_id();
        self.staging += staging;
        self.readbacks.insert(
            rb_id,
            SimReadback {
                device: dev_id,
                data: out,
                staging,
            },
        );
        let handle = heap.construct(
            "$vm_gpu_readback",
            vec![Value::Int64(dev_id), Value::Int64(rb_id)],
        )?;
        ok(heap, handle)
    }

    pub(super) fn copy_buf_tex(
        &mut self,
        heap: &mut Heap,
        args: &[Value],
        b2t: bool,
    ) -> Result<Value, Error> {
        let dev_id = handle1(heap, &args[0], "$vm_gpu_device")?;
        if !self.devices.contains_key(&dev_id) {
            return graphics_error(heap, "Closed", "closed device");
        }
        let (ba, ta) = if b2t {
            (&args[1], &args[2])
        } else {
            (&args[2], &args[1])
        };
        let (bo, bid) = handle2(heap, ba, "$vm_gpu_buffer")?;
        let (to, tid) = handle2(heap, ta, "$vm_gpu_texture")?;
        if bo != dev_id || to != dev_id {
            return graphics_error(heap, "Invalid", "wrong device");
        }
        let Some(xfer) = parse_transfer(heap, &args[3])? else {
            return graphics_error(heap, "Invalid", "negative transfer field");
        };
        if !xfer.bpr.is_multiple_of(ROW_ALIGN) {
            return graphics_error(heap, "Invalid", "bytes_per_row must be a multiple of 256");
        }
        let Some(tex) = self.textures.get_mut(&tid) else {
            return graphics_error(heap, "Closed", "destroyed texture");
        };
        let Some(buf) = self.buffers.get_mut(&bid) else {
            return graphics_error(heap, "Closed", "destroyed buffer");
        };
        if !tex.copyable {
            return graphics_error(heap, "Unsupported", "depth format");
        }
        if b2t && ((buf.usage & BUF_COPY_SRC) == 0 || (tex.usage & TEX_COPY_DST) == 0) {
            return graphics_error(heap, "Invalid", "missing copy usage");
        }
        if !b2t && ((tex.usage & TEX_COPY_SRC) == 0 || (buf.usage & BUF_COPY_DST) == 0) {
            return graphics_error(heap, "Invalid", "missing copy usage");
        }
        let reg = xfer.region;
        if reg.mip >= tex.mips || !xfer.offset.is_multiple_of(tex.bpp) {
            return graphics_error(heap, "Invalid", "invalid mip or offset alignment");
        }
        let mw = (tex.width >> reg.mip).max(1);
        let mh = (tex.height >> reg.mip).max(1);
        if reg.x + reg.width > mw || reg.y + reg.height > mh {
            return graphics_error(heap, "Invalid", "region oob");
        }
        if reg.width == 0 || reg.height == 0 {
            return ok(heap, Value::Unit);
        }
        let row_bytes = reg.width * tex.bpp;
        if xfer.bpr < row_bytes
            || xfer.offset + xfer.bpr * (reg.height - 1) + row_bytes > buf.data.len()
        {
            return graphics_error(heap, "Invalid", "buffer layout oob");
        }
        let level = &mut tex.levels[reg.mip];
        for row in 0..reg.height {
            let boff = xfer.offset + row * xfer.bpr;
            let toff = ((reg.y + row) * mw + reg.x) * tex.bpp;
            if b2t {
                level[toff..toff + row_bytes].copy_from_slice(&buf.data[boff..boff + row_bytes]);
            } else {
                buf.data[boff..boff + row_bytes].copy_from_slice(&level[toff..toff + row_bytes]);
            }
        }
        ok(heap, Value::Unit)
    }

    pub(super) fn create_texture_view(
        &mut self,
        heap: &mut Heap,
        dev: &Value,
        tex_v: &Value,
        desc: &Value,
    ) -> Result<Value, Error> {
        let dev_id = handle1(heap, dev, "$vm_gpu_device")?;
        if !self.devices.contains_key(&dev_id) {
            return graphics_error(heap, "Closed", "closed device");
        }
        let (owner, tid) = handle2(heap, tex_v, "$vm_gpu_texture")?;
        if owner != dev_id {
            return graphics_error(heap, "Invalid", "wrong device");
        }
        let Some(tex) = self.textures.get(&tid) else {
            return graphics_error(heap, "Closed", "destroyed texture");
        };
        let Some(base) = non_neg(int_field(heap, desc, "base_mip_level")?) else {
            return graphics_error(heap, "Invalid", "invalid base_mip_level");
        };
        if base >= tex.mips {
            return graphics_error(heap, "Invalid", "invalid base_mip_level");
        }
        let cnt_v = record_field(heap, desc, "mip_level_count")?;
        if heap.tag(cnt_v)? == "Prelude.Option.Some" {
            let Value::Int(raw) = *heap.field(cnt_v, 0)? else {
                return graphics_error(heap, "Invalid", "invalid mip_level_count");
            };
            let Some(count) = non_neg(raw) else {
                return graphics_error(heap, "Invalid", "invalid mip_level_count range");
            };
            if count == 0 || base + count > tex.mips {
                return graphics_error(heap, "Invalid", "invalid mip_level_count range");
            }
        }
        let id = self.alloc_id();
        self.views.insert(id, (dev_id, tid));
        let h = heap.construct(
            "$vm_gpu_texture_view",
            vec![Value::Int64(dev_id), Value::Int64(id)],
        )?;
        ok(heap, h)
    }

    pub(super) fn create_sampler(&mut self, heap: &mut Heap, dev: &Value) -> Result<Value, Error> {
        let dev_id = handle1(heap, dev, "$vm_gpu_device")?;
        if !self.devices.contains_key(&dev_id) {
            return graphics_error(heap, "Closed", "closed device");
        }
        let id = self.alloc_id();
        self.samplers.insert(id, dev_id);
        let h = heap.construct(
            "$vm_gpu_sampler",
            vec![Value::Int64(dev_id), Value::Int64(id)],
        )?;
        ok(heap, h)
    }
}

fn parse_region(heap: &Heap, val: &Value) -> Result<Option<Region>, Error> {
    let (Some(mip), Some(x), Some(y), Some(width), Some(height)) = (
        non_neg(int_field(heap, val, "mip_level")?),
        non_neg(int_field(heap, val, "x")?),
        non_neg(int_field(heap, val, "y")?),
        non_neg(int_field(heap, val, "width")?),
        non_neg(int_field(heap, val, "height")?),
    ) else {
        return Ok(None);
    };
    Ok(Some(Region {
        mip,
        x,
        y,
        width,
        height,
    }))
}

fn parse_transfer(heap: &Heap, val: &Value) -> Result<Option<Transfer>, Error> {
    let Some(region) = parse_region(heap, val)? else {
        return Ok(None);
    };
    let (Some(offset), Some(bpr)) = (
        non_neg(int_field(heap, val, "offset")?),
        non_neg(int_field(heap, val, "bytes_per_row")?),
    ) else {
        return Ok(None);
    };
    Ok(Some(Transfer {
        region,
        offset,
        bpr,
    }))
}
