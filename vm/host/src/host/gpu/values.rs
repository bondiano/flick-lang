//! Flick `Value` parsing for GPU resource handles, descriptors, and transfer
//! arguments. Pure layout/alignment/bounds checks live in `validate.rs`.

use flick_vm_core::{Error, Heap, Value};

use super::super::error_map::{expect_int, list_slice, option_some, record_field};
use super::validate::{validate_buffer_spec, validate_texture_spec, validate_texture_view_spec};
use super::{Failure, MAX_DEVICE_BYTES};

pub(super) fn limits(dimension: i32, bytes: i32) -> Result<wgpu::Limits, Failure> {
    if dimension < 0 || bytes < 0 {
        return Err(Failure::new(
            "Invalid",
            "graphics limits cannot be negative",
        ));
    }
    let mut limits = wgpu::Limits {
        max_texture_dimension_2d: wgpu::Limits::default().max_texture_dimension_2d,
        ..wgpu::Limits::downlevel_defaults()
    };
    if dimension != 0 {
        limits.max_texture_dimension_2d = dimension.unsigned_abs();
    }
    if bytes != 0 {
        limits.max_buffer_size = u64::from(bytes.unsigned_abs());
    }
    if limits.max_buffer_size > MAX_DEVICE_BYTES {
        return Err(Failure::new(
            "OutOfMemory",
            "graphics buffer limit exceeds 1 GiB",
        ));
    }
    Ok(limits)
}

pub(super) fn descriptor(heap: &Heap, config: &Value) -> Result<wgpu::Limits, Failure> {
    let field = |name| {
        record_field(heap, config, name)
            .and_then(expect_int)
            .map_err(|_| Failure::new("Invalid", format!("invalid graphics limit {name}")))
    };
    limits(
        field("max_texture_dimension_2d")?,
        field("max_buffer_size")?,
    )
}

pub(super) const BUFFER: &str = "$vm_gpu_buffer";
pub(super) const TEXTURE: &str = "$vm_gpu_texture";
pub(super) const TEXTURE_VIEW: &str = "$vm_gpu_texture_view";
pub(super) const SAMPLER: &str = "$vm_gpu_sampler";
pub(super) const READBACK: &str = "$vm_gpu_readback";

pub(super) fn child_handle(
    heap: &Heap,
    val: &Value,
    expected_tag: &str,
) -> Result<(i64, i64), Error> {
    let tag = heap.tag(val)?;
    if tag != expected_tag {
        return Err(Error::UnsupportedPrimitive(format!(
            "expected {expected_tag} handle, got {tag}"
        )));
    }
    match (heap.field(val, 0)?, heap.field(val, 1)?) {
        (Value::Int64(device_id), Value::Int64(resource_id)) => Ok((*device_id, *resource_id)),
        _ => Err(Error::UnsupportedPrimitive(format!(
            "malformed {expected_tag} handle"
        ))),
    }
}

pub(super) fn construct_child_handle(
    heap: &mut Heap,
    tag: &str,
    device_id: i64,
    resource_id: i64,
) -> Result<Value, Error> {
    heap.construct(
        tag,
        vec![Value::Int64(device_id), Value::Int64(resource_id)],
    )
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct FormatSpec {
    pub(super) format: wgpu::TextureFormat,
    pub(super) bpp: u32,
    pub(super) copyable: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct BufferSpec {
    pub(super) size: u64,
    pub(super) usage: wgpu::BufferUsages,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct TextureSpec {
    pub(super) width: u32,
    pub(super) height: u32,
    pub(super) mip_level_count: u32,
    pub(super) format: FormatSpec,
    pub(super) usage: wgpu::TextureUsages,
    pub(super) bytes: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct TextureViewSpec {
    pub(super) base_mip_level: u32,
    pub(super) mip_level_count: Option<u32>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct SamplerSpec {
    pub(super) mag_filter: wgpu::FilterMode,
    pub(super) min_filter: wgpu::FilterMode,
    pub(super) mipmap_filter: wgpu::FilterMode,
    pub(super) address_mode_u: wgpu::AddressMode,
    pub(super) address_mode_v: wgpu::AddressMode,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct BufferRangeSpec {
    pub(super) offset: u64,
    pub(super) size: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct BufferCopySpec {
    pub(super) src_offset: u64,
    pub(super) dst_offset: u64,
    pub(super) size: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct TextureRegionSpec {
    pub(super) mip_level: u32,
    pub(super) x: u32,
    pub(super) y: u32,
    pub(super) width: u32,
    pub(super) height: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct TextureTransferSpec {
    pub(super) region: TextureRegionSpec,
    pub(super) offset: u64,
    pub(super) bytes_per_row: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct BufferMeta {
    pub(super) size: u64,
    pub(super) usage: wgpu::BufferUsages,
    pub(super) mapped: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct TextureMeta {
    pub(super) width: u32,
    pub(super) height: u32,
    pub(super) mip_level_count: u32,
    pub(super) format: FormatSpec,
    pub(super) usage: wgpu::TextureUsages,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum BufferReadMode {
    Empty,
    Staging,
    DirectMap { map_start: u64, slice_offset: usize },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum CopyDirection {
    BufferToTexture,
    TextureToBuffer,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct TextureReadbackLayout {
    pub(super) unpadded_bpr: u32,
    pub(super) padded_bpr: u32,
    pub(super) staging_size: u64,
}

pub(super) fn int_field(heap: &Heap, rec: &Value, name: &str) -> Result<i32, Failure> {
    record_field(heap, rec, name)
        .and_then(expect_int)
        .map_err(|_| Failure::new("Invalid", format!("invalid graphics field {name}")))
}

pub(super) fn non_negative_u32(value: i32, field: &str) -> Result<u32, Failure> {
    if value < 0 {
        return Err(Failure::new(
            "Invalid",
            format!("{field} cannot be negative"),
        ));
    }
    Ok(value.unsigned_abs())
}

pub(super) fn positive_u32(value: i32, field: &str) -> Result<u32, Failure> {
    if value <= 0 {
        return Err(Failure::new("Invalid", format!("{field} must be positive")));
    }
    Ok(value.unsigned_abs())
}

pub(super) fn non_negative_u64(value: i32, field: &str) -> Result<u64, Failure> {
    Ok(u64::from(non_negative_u32(value, field)?))
}

pub(super) fn parse_buffer_descriptor(
    heap: &Heap,
    desc: &Value,
    max_buffer_size: u64,
) -> Result<BufferSpec, Failure> {
    let size = int_field(heap, desc, "size")?;
    let usage_val = record_field(heap, desc, "usage")
        .map_err(|_| Failure::new("Invalid", "missing buffer usage"))?;
    let items = list_slice(heap, usage_val)
        .map_err(|_| Failure::new("Invalid", "invalid buffer usage list"))?;
    let mut usage = wgpu::BufferUsages::empty();
    for item in items {
        let tag = heap
            .tag(item)
            .map_err(|_| Failure::new("Invalid", "invalid buffer usage tag"))?;
        let flag = match tag {
            "Vm.Graphics.Core.BufferUsage.BufferVertex" => wgpu::BufferUsages::VERTEX,
            "Vm.Graphics.Core.BufferUsage.BufferIndex" => wgpu::BufferUsages::INDEX,
            "Vm.Graphics.Core.BufferUsage.BufferUniform" => wgpu::BufferUsages::UNIFORM,
            "Vm.Graphics.Core.BufferUsage.BufferCopySrc" => wgpu::BufferUsages::COPY_SRC,
            "Vm.Graphics.Core.BufferUsage.BufferCopyDst" => wgpu::BufferUsages::COPY_DST,
            "Vm.Graphics.Core.BufferUsage.BufferMapRead" => wgpu::BufferUsages::MAP_READ,
            _ => {
                return Err(Failure::new(
                    "Invalid",
                    format!("unknown buffer usage {tag}"),
                ));
            }
        };
        usage |= flag;
    }
    validate_buffer_spec(size, usage, max_buffer_size)
}

pub(super) fn parse_texture_format(tag: &str) -> Result<FormatSpec, Failure> {
    Ok(match tag {
        "Vm.Graphics.Core.TextureFormat.Rgba8Unorm" => FormatSpec {
            format: wgpu::TextureFormat::Rgba8Unorm,
            bpp: 4,
            copyable: true,
        },
        "Vm.Graphics.Core.TextureFormat.Rgba8UnormSrgb" => FormatSpec {
            format: wgpu::TextureFormat::Rgba8UnormSrgb,
            bpp: 4,
            copyable: true,
        },
        "Vm.Graphics.Core.TextureFormat.Bgra8Unorm" => FormatSpec {
            format: wgpu::TextureFormat::Bgra8Unorm,
            bpp: 4,
            copyable: true,
        },
        "Vm.Graphics.Core.TextureFormat.Bgra8UnormSrgb" => FormatSpec {
            format: wgpu::TextureFormat::Bgra8UnormSrgb,
            bpp: 4,
            copyable: true,
        },
        "Vm.Graphics.Core.TextureFormat.R8Unorm" => FormatSpec {
            format: wgpu::TextureFormat::R8Unorm,
            bpp: 1,
            copyable: true,
        },
        "Vm.Graphics.Core.TextureFormat.Depth24Plus" => FormatSpec {
            format: wgpu::TextureFormat::Depth24Plus,
            bpp: 4,
            copyable: false,
        },
        _ => {
            return Err(Failure::new(
                "Unsupported",
                format!("unsupported texture format {tag}"),
            ));
        }
    })
}

#[cfg(feature = "window")]
pub(super) fn format_spec_from_wgpu(format: wgpu::TextureFormat) -> Result<FormatSpec, Failure> {
    Ok(match format {
        wgpu::TextureFormat::Rgba8Unorm
        | wgpu::TextureFormat::Rgba8UnormSrgb
        | wgpu::TextureFormat::Bgra8Unorm
        | wgpu::TextureFormat::Bgra8UnormSrgb => FormatSpec {
            format,
            bpp: 4,
            copyable: true,
        },
        wgpu::TextureFormat::R8Unorm => FormatSpec {
            format,
            bpp: 1,
            copyable: true,
        },
        other => {
            return Err(Failure::new(
                "Unsupported",
                format!("unsupported window surface format {other:?}"),
            ));
        }
    })
}

pub(super) fn parse_texture_descriptor(
    heap: &Heap,
    desc: &Value,
    max_dim: u32,
) -> Result<TextureSpec, Failure> {
    let width = int_field(heap, desc, "width")?;
    let height = int_field(heap, desc, "height")?;
    let mips = int_field(heap, desc, "mip_level_count")?;
    let format_val = record_field(heap, desc, "format")
        .map_err(|_| Failure::new("Invalid", "missing texture format"))?;
    let format_tag = heap
        .tag(format_val)
        .map_err(|_| Failure::new("Invalid", "invalid texture format"))?;
    let format = parse_texture_format(format_tag)?;
    let usage_val = record_field(heap, desc, "usage")
        .map_err(|_| Failure::new("Invalid", "missing texture usage"))?;
    let items = list_slice(heap, usage_val)
        .map_err(|_| Failure::new("Invalid", "invalid texture usage list"))?;
    let mut usage = wgpu::TextureUsages::empty();
    for item in items {
        let tag = heap
            .tag(item)
            .map_err(|_| Failure::new("Invalid", "invalid texture usage tag"))?;
        let flag = match tag {
            "Vm.Graphics.Core.TextureUsage.TextureCopySrc" => wgpu::TextureUsages::COPY_SRC,
            "Vm.Graphics.Core.TextureUsage.TextureCopyDst" => wgpu::TextureUsages::COPY_DST,
            "Vm.Graphics.Core.TextureUsage.TextureBinding" => wgpu::TextureUsages::TEXTURE_BINDING,
            "Vm.Graphics.Core.TextureUsage.RenderAttachment" => {
                wgpu::TextureUsages::RENDER_ATTACHMENT
            }
            _ => {
                return Err(Failure::new(
                    "Invalid",
                    format!("unknown texture usage {tag}"),
                ));
            }
        };
        usage |= flag;
    }
    validate_texture_spec(width, height, mips, format, usage, max_dim)
}

pub(super) fn parse_texture_view_descriptor(
    heap: &Heap,
    desc: &Value,
    tex_mips: u32,
) -> Result<TextureViewSpec, Failure> {
    let base_mip = int_field(heap, desc, "base_mip_level")?;
    let count_val = record_field(heap, desc, "mip_level_count")
        .map_err(|_| Failure::new("Invalid", "missing mip_level_count"))?;
    let count = match option_some(heap, count_val)
        .map_err(|_| Failure::new("Invalid", "invalid mip_level_count option"))?
    {
        Some(v) => Some(
            expect_int(v)
                .map_err(|_| Failure::new("Invalid", "invalid mip_level_count integer"))?,
        ),
        None => None,
    };
    validate_texture_view_spec(tex_mips, base_mip, count)
}

fn parse_filter(heap: &Heap, rec: &Value, field: &str) -> Result<wgpu::FilterMode, Failure> {
    let val = record_field(heap, rec, field)
        .map_err(|_| Failure::new("Invalid", format!("missing {field}")))?;
    match heap
        .tag(val)
        .map_err(|_| Failure::new("Invalid", format!("invalid {field}")))?
    {
        "Vm.Graphics.Core.FilterMode.Nearest" => Ok(wgpu::FilterMode::Nearest),
        "Vm.Graphics.Core.FilterMode.Linear" => Ok(wgpu::FilterMode::Linear),
        other => Err(Failure::new(
            "Invalid",
            format!("unknown filter mode {other}"),
        )),
    }
}

fn parse_address(heap: &Heap, rec: &Value, field: &str) -> Result<wgpu::AddressMode, Failure> {
    let val = record_field(heap, rec, field)
        .map_err(|_| Failure::new("Invalid", format!("missing {field}")))?;
    match heap
        .tag(val)
        .map_err(|_| Failure::new("Invalid", format!("invalid {field}")))?
    {
        "Vm.Graphics.Core.AddressMode.ClampToEdge" => Ok(wgpu::AddressMode::ClampToEdge),
        "Vm.Graphics.Core.AddressMode.Repeat" => Ok(wgpu::AddressMode::Repeat),
        "Vm.Graphics.Core.AddressMode.MirrorRepeat" => Ok(wgpu::AddressMode::MirrorRepeat),
        other => Err(Failure::new(
            "Invalid",
            format!("unknown address mode {other}"),
        )),
    }
}

pub(super) fn parse_sampler_descriptor(heap: &Heap, desc: &Value) -> Result<SamplerSpec, Failure> {
    Ok(SamplerSpec {
        mag_filter: parse_filter(heap, desc, "mag_filter")?,
        min_filter: parse_filter(heap, desc, "min_filter")?,
        mipmap_filter: parse_filter(heap, desc, "mipmap_filter")?,
        address_mode_u: parse_address(heap, desc, "address_mode_u")?,
        address_mode_v: parse_address(heap, desc, "address_mode_v")?,
    })
}

pub(super) fn parse_buffer_range(heap: &Heap, val: &Value) -> Result<BufferRangeSpec, Failure> {
    Ok(BufferRangeSpec {
        offset: non_negative_u64(int_field(heap, val, "offset")?, "offset")?,
        size: non_negative_u64(int_field(heap, val, "size")?, "size")?,
    })
}

pub(super) fn parse_buffer_copy(heap: &Heap, val: &Value) -> Result<BufferCopySpec, Failure> {
    Ok(BufferCopySpec {
        src_offset: non_negative_u64(int_field(heap, val, "src_offset")?, "src_offset")?,
        dst_offset: non_negative_u64(int_field(heap, val, "dst_offset")?, "dst_offset")?,
        size: non_negative_u64(int_field(heap, val, "size")?, "size")?,
    })
}

pub(super) fn parse_texture_region(heap: &Heap, val: &Value) -> Result<TextureRegionSpec, Failure> {
    Ok(TextureRegionSpec {
        mip_level: non_negative_u32(int_field(heap, val, "mip_level")?, "mip_level")?,
        x: non_negative_u32(int_field(heap, val, "x")?, "x")?,
        y: non_negative_u32(int_field(heap, val, "y")?, "y")?,
        width: non_negative_u32(int_field(heap, val, "width")?, "width")?,
        height: non_negative_u32(int_field(heap, val, "height")?, "height")?,
    })
}

pub(super) fn parse_texture_transfer(
    heap: &Heap,
    val: &Value,
) -> Result<TextureTransferSpec, Failure> {
    Ok(TextureTransferSpec {
        region: parse_texture_region(heap, val)?,
        offset: non_negative_u64(int_field(heap, val, "offset")?, "offset")?,
        bytes_per_row: non_negative_u32(int_field(heap, val, "bytes_per_row")?, "bytes_per_row")?,
    })
}
