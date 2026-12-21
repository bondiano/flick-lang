//! Pure validation and row-layout math for GPU buffers, textures, views, and
//! checked transfers. Executed before any `wgpu` call so invalid inputs never
//! panic the driver and are deterministically testable without an adapter.

use super::Failure;
use super::values::{
    BufferCopySpec, BufferMeta, BufferRangeSpec, BufferReadMode, BufferSpec, CopyDirection,
    FormatSpec, TextureMeta, TextureReadbackLayout, TextureRegionSpec, TextureSpec,
    TextureTransferSpec, TextureViewSpec, non_negative_u32, non_negative_u64, positive_u32,
};

pub(super) fn max_mip_levels(width: u32, height: u32) -> u32 {
    let max_dim = width.max(height);
    if max_dim == 0 {
        0
    } else {
        32 - max_dim.leading_zeros()
    }
}

pub(super) fn texture_byte_size(
    width: u32,
    height: u32,
    mip_level_count: u32,
    bpp: u32,
) -> Option<u64> {
    let mut total: u64 = 0;
    let bpp = u64::from(bpp);
    for mip in 0..mip_level_count {
        let mw = u64::from((width >> mip).max(1));
        let mh = u64::from((height >> mip).max(1));
        let level_bytes = mw.checked_mul(mh)?.checked_mul(bpp)?;
        total = total.checked_add(level_bytes)?;
    }
    Some(total)
}

pub(super) fn align_up_u32(value: u32, align: u32) -> Option<u32> {
    if value == 0 {
        return Some(0);
    }
    let rem = value % align;
    if rem == 0 {
        Some(value)
    } else {
        value.checked_add(align - rem)
    }
}

pub(super) fn validate_buffer_spec(
    size: i32,
    usage: wgpu::BufferUsages,
    max_buffer_size: u64,
) -> Result<BufferSpec, Failure> {
    let size = u64::from(positive_u32(size, "buffer size")?);
    if usage.is_empty() {
        return Err(Failure::new("Invalid", "buffer usage cannot be empty"));
    }
    if usage.contains(wgpu::BufferUsages::MAP_READ)
        && !(usage - wgpu::BufferUsages::MAP_READ - wgpu::BufferUsages::COPY_DST).is_empty()
    {
        return Err(Failure::new(
            "Invalid",
            "BufferMapRead usage may only be combined with BufferCopyDst",
        ));
    }
    if size > max_buffer_size {
        return Err(Failure::new(
            "OutOfMemory",
            "buffer size exceeds device max_buffer_size",
        ));
    }
    Ok(BufferSpec { size, usage })
}

pub(super) fn validate_texture_spec(
    width: i32,
    height: i32,
    mip_level_count: i32,
    format: FormatSpec,
    usage: wgpu::TextureUsages,
    max_dim: u32,
) -> Result<TextureSpec, Failure> {
    let width = positive_u32(width, "texture width")?;
    let height = positive_u32(height, "texture height")?;
    let mip_level_count = positive_u32(mip_level_count, "mip_level_count")?;
    if usage.is_empty() {
        return Err(Failure::new("Invalid", "texture usage cannot be empty"));
    }
    if width > max_dim || height > max_dim {
        return Err(Failure::new(
            "Invalid",
            "texture dimensions exceed device max_texture_dimension_2d",
        ));
    }
    if mip_level_count > max_mip_levels(width, height) {
        return Err(Failure::new(
            "Invalid",
            "mip_level_count exceeds maximum mip levels for texture dimensions",
        ));
    }
    if !format.copyable
        && usage.intersects(wgpu::TextureUsages::COPY_SRC | wgpu::TextureUsages::COPY_DST)
    {
        return Err(Failure::new(
            "Unsupported",
            "depth texture format does not support copy usage",
        ));
    }
    let bytes = texture_byte_size(width, height, mip_level_count, format.bpp)
        .ok_or_else(|| Failure::new("OutOfMemory", "texture byte size overflow"))?;
    Ok(TextureSpec {
        width,
        height,
        mip_level_count,
        format,
        usage,
        bytes,
    })
}

pub(super) fn validate_texture_view_spec(
    tex_mips: u32,
    base_mip: i32,
    mip_count: Option<i32>,
) -> Result<TextureViewSpec, Failure> {
    let base_mip_level = non_negative_u32(base_mip, "base_mip_level")?;
    if base_mip_level >= tex_mips {
        return Err(Failure::new(
            "Invalid",
            "base_mip_level exceeds texture mip_level_count",
        ));
    }
    let mip_level_count = match mip_count {
        Some(raw) => {
            let count = positive_u32(raw, "mip_level_count")?;
            let end = base_mip_level
                .checked_add(count)
                .ok_or_else(|| Failure::new("Invalid", "mip range overflow"))?;
            if end > tex_mips {
                return Err(Failure::new(
                    "Invalid",
                    "texture view mip range exceeds texture mip_level_count",
                ));
            }
            Some(count)
        }
        None => None,
    };
    Ok(TextureViewSpec {
        base_mip_level,
        mip_level_count,
    })
}

pub(super) fn validate_buffer_write(
    buf: BufferMeta,
    offset: i32,
    data_len: usize,
) -> Result<u64, Failure> {
    if !buf.usage.contains(wgpu::BufferUsages::COPY_DST) {
        return Err(Failure::new("Invalid", "buffer lacks BufferCopyDst usage"));
    }
    if buf.mapped {
        return Err(Failure::new(
            "Invalid",
            "cannot write to a buffer while a readback is pending",
        ));
    }
    let offset = non_negative_u64(offset, "offset")?;
    let len = u64::try_from(data_len)
        .map_err(|_| Failure::new("Invalid", "buffer write size overflow"))?;
    if !offset.is_multiple_of(wgpu::COPY_BUFFER_ALIGNMENT) {
        return Err(Failure::new(
            "Invalid",
            "buffer write offset must be a multiple of 4",
        ));
    }
    if !len.is_multiple_of(wgpu::COPY_BUFFER_ALIGNMENT) {
        return Err(Failure::new(
            "Invalid",
            "buffer write length must be a multiple of 4",
        ));
    }
    let end = offset
        .checked_add(len)
        .ok_or_else(|| Failure::new("Invalid", "buffer write range overflow"))?;
    if end > buf.size {
        return Err(Failure::new(
            "Invalid",
            "buffer write range exceeds buffer size",
        ));
    }
    Ok(offset)
}

pub(super) fn validate_buffer_copy(
    same_buffer: bool,
    src: BufferMeta,
    dst: BufferMeta,
    copy: BufferCopySpec,
) -> Result<(), Failure> {
    if same_buffer {
        return Err(Failure::new("Invalid", "cannot copy a buffer into itself"));
    }
    if !src.usage.contains(wgpu::BufferUsages::COPY_SRC) {
        return Err(Failure::new(
            "Invalid",
            "source buffer lacks BufferCopySrc usage",
        ));
    }
    if !dst.usage.contains(wgpu::BufferUsages::COPY_DST) {
        return Err(Failure::new(
            "Invalid",
            "destination buffer lacks BufferCopyDst usage",
        ));
    }
    if src.mapped || dst.mapped {
        return Err(Failure::new(
            "Invalid",
            "cannot copy a buffer while a readback is pending",
        ));
    }
    if !copy.src_offset.is_multiple_of(wgpu::COPY_BUFFER_ALIGNMENT)
        || !copy.dst_offset.is_multiple_of(wgpu::COPY_BUFFER_ALIGNMENT)
        || !copy.size.is_multiple_of(wgpu::COPY_BUFFER_ALIGNMENT)
    {
        return Err(Failure::new(
            "Invalid",
            "buffer copy offsets and size must be multiples of 4",
        ));
    }
    let src_end = copy
        .src_offset
        .checked_add(copy.size)
        .ok_or_else(|| Failure::new("Invalid", "source buffer copy range overflow"))?;
    if src_end > src.size {
        return Err(Failure::new(
            "Invalid",
            "source buffer copy range exceeds buffer size",
        ));
    }
    let dst_end = copy
        .dst_offset
        .checked_add(copy.size)
        .ok_or_else(|| Failure::new("Invalid", "destination buffer copy range overflow"))?;
    if dst_end > dst.size {
        return Err(Failure::new(
            "Invalid",
            "destination buffer copy range exceeds buffer size",
        ));
    }
    Ok(())
}

pub(super) fn validate_buffer_read(
    buf: BufferMeta,
    range: BufferRangeSpec,
) -> Result<BufferReadMode, Failure> {
    let can_copy = buf.usage.contains(wgpu::BufferUsages::COPY_SRC);
    let can_map = buf.usage.contains(wgpu::BufferUsages::MAP_READ);
    if !can_copy && !can_map {
        return Err(Failure::new(
            "Invalid",
            "buffer requires BufferCopySrc or BufferMapRead usage for readback",
        ));
    }
    if !range.offset.is_multiple_of(wgpu::COPY_BUFFER_ALIGNMENT)
        || !range.size.is_multiple_of(wgpu::COPY_BUFFER_ALIGNMENT)
    {
        return Err(Failure::new(
            "Invalid",
            "buffer read offset and size must be multiples of 4",
        ));
    }
    let end = range
        .offset
        .checked_add(range.size)
        .ok_or_else(|| Failure::new("Invalid", "buffer read range overflow"))?;
    if end > buf.size {
        return Err(Failure::new(
            "Invalid",
            "buffer read range exceeds buffer size",
        ));
    }
    if range.size == 0 {
        return Ok(BufferReadMode::Empty);
    }
    if can_copy {
        return Ok(BufferReadMode::Staging);
    }
    if buf.mapped {
        return Err(Failure::new(
            "Invalid",
            "buffer already has a pending readback",
        ));
    }
    let rem = range.offset % wgpu::MAP_ALIGNMENT;
    let map_start = range.offset - rem;
    let slice_offset =
        usize::try_from(rem).map_err(|_| Failure::new("Invalid", "offset overflow"))?;
    Ok(BufferReadMode::DirectMap {
        map_start,
        slice_offset,
    })
}

pub(super) fn validate_texture_region(
    tex: TextureMeta,
    region: TextureRegionSpec,
) -> Result<(), Failure> {
    if region.mip_level >= tex.mip_level_count {
        return Err(Failure::new(
            "Invalid",
            "mip_level exceeds texture mip_level_count",
        ));
    }
    let mip_w = (tex.width >> region.mip_level).max(1);
    let mip_h = (tex.height >> region.mip_level).max(1);
    let end_x = region
        .x
        .checked_add(region.width)
        .ok_or_else(|| Failure::new("Invalid", "texture x + width overflow"))?;
    let end_y = region
        .y
        .checked_add(region.height)
        .ok_or_else(|| Failure::new("Invalid", "texture y + height overflow"))?;
    if end_x > mip_w || end_y > mip_h {
        return Err(Failure::new(
            "Invalid",
            "texture region exceeds mip level dimensions",
        ));
    }
    Ok(())
}

fn required_image_bytes(
    width: u32,
    height: u32,
    bpp: u32,
    bytes_per_row: u32,
) -> Result<u64, Failure> {
    let row_bytes = u64::from(width)
        .checked_mul(u64::from(bpp))
        .ok_or_else(|| Failure::new("Invalid", "texture row byte size overflow"))?;
    if u64::from(bytes_per_row) < row_bytes {
        return Err(Failure::new(
            "Invalid",
            "bytes_per_row is smaller than one row of texels",
        ));
    }
    u64::from(bytes_per_row)
        .checked_mul(u64::from(height - 1))
        .and_then(|rows| rows.checked_add(row_bytes))
        .ok_or_else(|| Failure::new("Invalid", "texture layout byte size overflow"))
}

pub(super) fn validate_texture_write(
    tex: TextureMeta,
    transfer: TextureTransferSpec,
    data_len: usize,
) -> Result<bool, Failure> {
    if !tex.format.copyable {
        return Err(Failure::new(
            "Unsupported",
            "depth texture format does not support texture writes",
        ));
    }
    if !tex.usage.contains(wgpu::TextureUsages::COPY_DST) {
        return Err(Failure::new(
            "Invalid",
            "texture lacks TextureCopyDst usage",
        ));
    }
    validate_texture_region(tex, transfer.region)?;
    let data_len = u64::try_from(data_len)
        .map_err(|_| Failure::new("Invalid", "texture write byte length overflow"))?;
    if transfer.region.width == 0 || transfer.region.height == 0 {
        if transfer.offset > data_len {
            return Err(Failure::new(
                "Invalid",
                "texture write offset exceeds source bytes",
            ));
        }
        return Ok(false);
    }
    let needed = required_image_bytes(
        transfer.region.width,
        transfer.region.height,
        tex.format.bpp,
        transfer.bytes_per_row,
    )?;
    let end = transfer
        .offset
        .checked_add(needed)
        .ok_or_else(|| Failure::new("Invalid", "texture write offset overflow"))?;
    if end > data_len {
        return Err(Failure::new(
            "Invalid",
            "source bytes shorter than texture write layout",
        ));
    }
    Ok(true)
}

pub(super) fn validate_buffer_texture_copy(
    dir: CopyDirection,
    buf: BufferMeta,
    tex: TextureMeta,
    transfer: TextureTransferSpec,
) -> Result<bool, Failure> {
    if buf.mapped {
        return Err(Failure::new(
            "Invalid",
            "cannot copy using a buffer while a readback is pending",
        ));
    }
    if !tex.format.copyable {
        return Err(Failure::new(
            "Unsupported",
            "depth texture format does not support buffer-texture copies",
        ));
    }
    match dir {
        CopyDirection::BufferToTexture => {
            if !buf.usage.contains(wgpu::BufferUsages::COPY_SRC) {
                return Err(Failure::new(
                    "Invalid",
                    "source buffer lacks BufferCopySrc usage",
                ));
            }
            if !tex.usage.contains(wgpu::TextureUsages::COPY_DST) {
                return Err(Failure::new(
                    "Invalid",
                    "destination texture lacks TextureCopyDst usage",
                ));
            }
        }
        CopyDirection::TextureToBuffer => {
            if !tex.usage.contains(wgpu::TextureUsages::COPY_SRC) {
                return Err(Failure::new(
                    "Invalid",
                    "source texture lacks TextureCopySrc usage",
                ));
            }
            if !buf.usage.contains(wgpu::BufferUsages::COPY_DST) {
                return Err(Failure::new(
                    "Invalid",
                    "destination buffer lacks BufferCopyDst usage",
                ));
            }
        }
    }
    validate_texture_region(tex, transfer.region)?;
    if !transfer.offset.is_multiple_of(u64::from(tex.format.bpp)) {
        return Err(Failure::new(
            "Invalid",
            "buffer offset must be aligned to texture texel byte size",
        ));
    }
    if !transfer
        .bytes_per_row
        .is_multiple_of(wgpu::COPY_BYTES_PER_ROW_ALIGNMENT)
    {
        return Err(Failure::new(
            "Invalid",
            "bytes_per_row must be a multiple of 256",
        ));
    }
    if transfer.region.width == 0 || transfer.region.height == 0 {
        if transfer.offset > buf.size {
            return Err(Failure::new("Invalid", "copy offset exceeds buffer size"));
        }
        return Ok(false);
    }
    let needed = required_image_bytes(
        transfer.region.width,
        transfer.region.height,
        tex.format.bpp,
        transfer.bytes_per_row,
    )?;
    let end = transfer
        .offset
        .checked_add(needed)
        .ok_or_else(|| Failure::new("Invalid", "buffer-texture copy offset overflow"))?;
    if end > buf.size {
        return Err(Failure::new(
            "Invalid",
            "buffer-texture copy exceeds buffer size",
        ));
    }
    Ok(true)
}

pub(super) fn compute_texture_readback_layout(
    tex: TextureMeta,
    region: TextureRegionSpec,
    max_buffer_size: u64,
) -> Result<Option<TextureReadbackLayout>, Failure> {
    if !tex.format.copyable {
        return Err(Failure::new(
            "Unsupported",
            "depth texture format does not support texture readback",
        ));
    }
    if !tex.usage.contains(wgpu::TextureUsages::COPY_SRC) {
        return Err(Failure::new(
            "Invalid",
            "texture lacks TextureCopySrc usage",
        ));
    }
    validate_texture_region(tex, region)?;
    if region.width == 0 || region.height == 0 {
        return Ok(None);
    }
    let unpadded_bpr = region
        .width
        .checked_mul(tex.format.bpp)
        .ok_or_else(|| Failure::new("Invalid", "texture readback row byte size overflow"))?;
    let padded_bpr = align_up_u32(unpadded_bpr, wgpu::COPY_BYTES_PER_ROW_ALIGNMENT)
        .ok_or_else(|| Failure::new("Invalid", "padded bytes_per_row overflow"))?;
    let staging_size = u64::from(padded_bpr)
        .checked_mul(u64::from(region.height))
        .ok_or_else(|| Failure::new("OutOfMemory", "texture readback staging size overflow"))?;
    if staging_size > max_buffer_size {
        return Err(Failure::new(
            "OutOfMemory",
            "texture readback staging buffer exceeds device max_buffer_size",
        ));
    }
    Ok(Some(TextureReadbackLayout {
        unpadded_bpr,
        padded_bpr,
        staging_size,
    }))
}

pub(super) fn unpack_texture_rows(
    mapped: &[u8],
    height: u32,
    unpadded_bpr: u32,
    padded_bpr: u32,
) -> Vec<u8> {
    let rows = height as usize;
    let unpadded = unpadded_bpr as usize;
    let padded = padded_bpr as usize;
    let mut out = Vec::with_capacity(rows.saturating_mul(unpadded));
    for row in 0..rows {
        let start = row * padded;
        out.extend_from_slice(&mapped[start..start + unpadded]);
    }
    out
}
