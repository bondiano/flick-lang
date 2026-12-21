//! Deterministic unit tests for pure GPU resource descriptor, layout,
//! alignment, overflow, and padded-row unpacking validation.

use super::validate::{
    compute_texture_readback_layout, max_mip_levels, texture_byte_size, unpack_texture_rows,
    validate_buffer_copy, validate_buffer_read, validate_buffer_spec, validate_buffer_texture_copy,
    validate_buffer_write, validate_texture_region, validate_texture_spec,
    validate_texture_view_spec, validate_texture_write,
};
use super::values::{
    BufferCopySpec, BufferMeta, BufferRangeSpec, BufferReadMode, CopyDirection, FormatSpec,
    TextureMeta, TextureRegionSpec, TextureTransferSpec, parse_texture_format,
};

fn rgba8() -> FormatSpec {
    parse_texture_format("Vm.Graphics.Core.TextureFormat.Rgba8Unorm").expect("rgba8")
}

fn r8() -> FormatSpec {
    parse_texture_format("Vm.Graphics.Core.TextureFormat.R8Unorm").expect("r8")
}

fn depth24() -> FormatSpec {
    parse_texture_format("Vm.Graphics.Core.TextureFormat.Depth24Plus").expect("depth24")
}

#[test]
fn buffer_descriptor_validation_rejects_zero_negative_empty_and_bad_map_read() {
    use wgpu::BufferUsages as U;
    assert_eq!(
        validate_buffer_spec(0, U::COPY_DST, 1024)
            .expect_err("zero")
            .reason,
        "Invalid"
    );
    assert_eq!(
        validate_buffer_spec(-4, U::COPY_DST, 1024)
            .expect_err("neg")
            .reason,
        "Invalid"
    );
    assert_eq!(
        validate_buffer_spec(16, U::empty(), 1024)
            .expect_err("empty")
            .reason,
        "Invalid"
    );
    for invalid_with_map in [U::VERTEX, U::INDEX, U::UNIFORM, U::COPY_SRC] {
        assert_eq!(
            validate_buffer_spec(16, U::MAP_READ | invalid_with_map, 1024)
                .expect_err("map_read combo")
                .reason,
            "Invalid"
        );
    }
    assert_eq!(
        validate_buffer_spec(1025, U::COPY_DST, 1024)
            .expect_err("limit")
            .reason,
        "OutOfMemory"
    );
    assert_eq!(
        validate_buffer_spec(1024, U::MAP_READ | U::COPY_DST, 1024)
            .expect("exact boundary")
            .size,
        1024
    );
    assert_eq!(
        validate_buffer_spec(64, U::VERTEX | U::COPY_DST | U::COPY_SRC, 1024)
            .expect("vertex+copy")
            .size,
        64
    );
}

#[test]
fn texture_descriptor_and_mip_accounting_validate_dimensions_formats_and_mips() {
    use wgpu::TextureUsages as U;
    assert_eq!(max_mip_levels(1, 1), 1);
    assert_eq!(max_mip_levels(4, 2), 3);
    assert_eq!(max_mip_levels(8192, 8192), 14);
    assert_eq!(texture_byte_size(4, 4, 3, 4), Some(64 + 16 + 4));
    assert_eq!(texture_byte_size(4, 2, 3, 1), Some(8 + 2 + 1));

    assert_eq!(
        validate_texture_spec(0, 4, 1, rgba8(), U::COPY_DST, 8192)
            .expect_err("zero width")
            .reason,
        "Invalid"
    );
    assert_eq!(
        validate_texture_spec(4, -1, 1, rgba8(), U::COPY_DST, 8192)
            .expect_err("neg height")
            .reason,
        "Invalid"
    );
    assert_eq!(
        validate_texture_spec(4, 4, 0, rgba8(), U::COPY_DST, 8192)
            .expect_err("zero mips")
            .reason,
        "Invalid"
    );
    assert_eq!(
        validate_texture_spec(4, 4, 4, rgba8(), U::COPY_DST, 8192)
            .expect_err("too many mips")
            .reason,
        "Invalid"
    );
    assert_eq!(
        validate_texture_spec(8193, 4, 1, rgba8(), U::COPY_DST, 8192)
            .expect_err("over max dim")
            .reason,
        "Invalid"
    );
    assert_eq!(
        validate_texture_spec(4, 4, 1, rgba8(), U::empty(), 8192)
            .expect_err("empty usage")
            .reason,
        "Invalid"
    );
    for copy_flag in [U::COPY_SRC, U::COPY_DST] {
        assert_eq!(
            validate_texture_spec(4, 4, 1, depth24(), U::RENDER_ATTACHMENT | copy_flag, 8192)
                .expect_err("depth copy")
                .reason,
            "Unsupported"
        );
    }
    let depth = validate_texture_spec(4, 4, 1, depth24(), U::RENDER_ATTACHMENT, 8192)
        .expect("depth render target");
    assert_eq!(depth.bytes, 64);
    let mipped = validate_texture_spec(4, 4, 3, rgba8(), U::COPY_DST | U::COPY_SRC, 8192)
        .expect("exact max mips");
    assert_eq!(mipped.bytes, 84);
}

#[test]
fn texture_view_mip_range_validation_checks_bounds_and_overflow() {
    assert_eq!(
        validate_texture_view_spec(3, -1, None)
            .expect_err("neg")
            .reason,
        "Invalid"
    );
    assert_eq!(
        validate_texture_view_spec(3, 3, None)
            .expect_err("oob")
            .reason,
        "Invalid"
    );
    assert_eq!(
        validate_texture_view_spec(3, 1, Some(0))
            .expect_err("zero")
            .reason,
        "Invalid"
    );
    assert_eq!(
        validate_texture_view_spec(3, 1, Some(3))
            .expect_err("past end")
            .reason,
        "Invalid"
    );
    assert_eq!(
        validate_texture_view_spec(3, 2, Some(i32::MAX))
            .expect_err("overflow")
            .reason,
        "Invalid"
    );
    let view = validate_texture_view_spec(3, 1, Some(2)).expect("exact boundary");
    assert_eq!(view.base_mip_level, 1);
    assert_eq!(view.mip_level_count, Some(2));
}

#[test]
fn buffer_write_and_copy_validation_covers_empty_boundary_alignment_and_self_copy() {
    use wgpu::BufferUsages as U;
    let dst = BufferMeta {
        size: 16,
        usage: U::COPY_DST | U::COPY_SRC,
        mapped: false,
    };
    let ro = BufferMeta {
        size: 16,
        usage: U::COPY_SRC,
        mapped: false,
    };

    assert_eq!(validate_buffer_write(dst, 16, 0).expect("empty at end"), 16);
    assert_eq!(validate_buffer_write(dst, 0, 16).expect("full write"), 0);
    assert_eq!(
        validate_buffer_write(dst, 4, 16).expect_err("oob").reason,
        "Invalid"
    );
    assert_eq!(
        validate_buffer_write(dst, 2, 4)
            .expect_err("unaligned offset")
            .reason,
        "Invalid"
    );
    assert_eq!(
        validate_buffer_write(dst, 0, 6)
            .expect_err("unaligned len")
            .reason,
        "Invalid"
    );
    assert_eq!(
        validate_buffer_write(dst, -4, 4)
            .expect_err("neg offset")
            .reason,
        "Invalid"
    );
    assert_eq!(
        validate_buffer_write(ro, 0, 4)
            .expect_err("no copy_dst")
            .reason,
        "Invalid"
    );
    assert_eq!(
        validate_buffer_write(
            BufferMeta {
                mapped: true,
                ..dst
            },
            0,
            4
        )
        .expect_err("mapped")
        .reason,
        "Invalid"
    );

    let copy = BufferCopySpec {
        src_offset: 4,
        dst_offset: 8,
        size: 8,
    };
    assert_eq!(
        validate_buffer_copy(true, dst, dst, copy)
            .expect_err("self")
            .reason,
        "Invalid"
    );
    validate_buffer_copy(false, ro, dst, copy).expect("exact boundary copy");
    validate_buffer_copy(
        false,
        ro,
        dst,
        BufferCopySpec {
            src_offset: 16,
            dst_offset: 16,
            size: 0,
        },
    )
    .expect("empty boundary copy");
    assert_eq!(
        validate_buffer_copy(
            false,
            ro,
            dst,
            BufferCopySpec {
                src_offset: u64::MAX - 3,
                dst_offset: 0,
                size: 8,
            }
        )
        .expect_err("overflow")
        .reason,
        "Invalid"
    );
}

#[test]
fn buffer_read_validation_selects_empty_staging_or_aligned_direct_map() {
    use wgpu::BufferUsages as U;
    let dst = BufferMeta {
        size: 16,
        usage: U::COPY_DST | U::COPY_SRC,
        mapped: false,
    };
    let map_buf = BufferMeta {
        size: 16,
        usage: U::MAP_READ | U::COPY_DST,
        mapped: false,
    };
    assert_eq!(
        validate_buffer_read(
            dst,
            BufferRangeSpec {
                offset: 16,
                size: 0
            }
        )
        .expect("empty"),
        BufferReadMode::Empty
    );
    assert_eq!(
        validate_buffer_read(dst, BufferRangeSpec { offset: 4, size: 8 }).expect("staging"),
        BufferReadMode::Staging
    );
    assert_eq!(
        validate_buffer_read(map_buf, BufferRangeSpec { offset: 4, size: 8 }).expect("direct map"),
        BufferReadMode::DirectMap {
            map_start: 0,
            slice_offset: 4,
        }
    );
    assert_eq!(
        validate_buffer_read(
            BufferMeta {
                mapped: true,
                ..map_buf
            },
            BufferRangeSpec { offset: 0, size: 8 }
        )
        .expect_err("double map")
        .reason,
        "Invalid"
    );
}

#[test]
fn texture_write_validation_handles_mip_extents_and_row_strides() {
    use wgpu::TextureUsages as TU;
    let tex = TextureMeta {
        width: 4,
        height: 4,
        mip_level_count: 3,
        format: rgba8(),
        usage: TU::COPY_SRC | TU::COPY_DST,
    };
    let mip1 = TextureRegionSpec {
        mip_level: 1,
        x: 0,
        y: 0,
        width: 2,
        height: 2,
    };
    validate_texture_region(tex, mip1).expect("mip 1 exact");
    assert_eq!(
        validate_texture_region(tex, TextureRegionSpec { width: 3, ..mip1 })
            .expect_err("mip 1 oob")
            .reason,
        "Invalid"
    );
    assert!(
        validate_texture_write(
            tex,
            TextureTransferSpec {
                region: mip1,
                offset: 0,
                bytes_per_row: 8,
            },
            16
        )
        .expect("tight write")
    );
    assert!(
        validate_texture_write(
            tex,
            TextureTransferSpec {
                region: mip1,
                offset: 0,
                bytes_per_row: 256,
            },
            264
        )
        .expect("padded exact boundary")
    );
    assert_eq!(
        validate_texture_write(
            tex,
            TextureTransferSpec {
                region: mip1,
                offset: 0,
                bytes_per_row: 256,
            },
            263
        )
        .expect_err("one byte short")
        .reason,
        "Invalid"
    );
    assert_eq!(
        validate_texture_write(
            tex,
            TextureTransferSpec {
                region: mip1,
                offset: 0,
                bytes_per_row: 4,
            },
            16
        )
        .expect_err("stride smaller than row")
        .reason,
        "Invalid"
    );
    assert!(
        !validate_texture_write(
            tex,
            TextureTransferSpec {
                region: TextureRegionSpec { width: 0, ..mip1 },
                offset: 0,
                bytes_per_row: 0,
            },
            0
        )
        .expect("empty texture write")
    );
}

#[test]
fn buffer_texture_copy_and_readback_unpacking_enforce_alignment() {
    use wgpu::BufferUsages as BU;
    use wgpu::TextureUsages as TU;
    let tex = TextureMeta {
        width: 4,
        height: 4,
        mip_level_count: 3,
        format: rgba8(),
        usage: TU::COPY_SRC | TU::COPY_DST,
    };
    let buf = BufferMeta {
        size: 512,
        usage: BU::COPY_SRC | BU::COPY_DST,
        mapped: false,
    };
    let mip1 = TextureRegionSpec {
        mip_level: 1,
        x: 0,
        y: 0,
        width: 2,
        height: 2,
    };
    assert_eq!(
        validate_buffer_texture_copy(
            CopyDirection::BufferToTexture,
            buf,
            tex,
            TextureTransferSpec {
                region: mip1,
                offset: 0,
                bytes_per_row: 8,
            }
        )
        .expect_err("unaligned bpr")
        .reason,
        "Invalid"
    );
    assert_eq!(
        validate_buffer_texture_copy(
            CopyDirection::TextureToBuffer,
            buf,
            tex,
            TextureTransferSpec {
                region: mip1,
                offset: 2,
                bytes_per_row: 256,
            }
        )
        .expect_err("unaligned offset")
        .reason,
        "Invalid"
    );
    assert!(
        validate_buffer_texture_copy(
            CopyDirection::TextureToBuffer,
            buf,
            tex,
            TextureTransferSpec {
                region: mip1,
                offset: 4,
                bytes_per_row: 256,
            }
        )
        .expect("valid padded copy")
    );

    let r8_tex = TextureMeta {
        width: 3,
        height: 2,
        mip_level_count: 1,
        format: r8(),
        usage: TU::COPY_SRC,
    };
    let layout = compute_texture_readback_layout(
        r8_tex,
        TextureRegionSpec {
            mip_level: 0,
            x: 0,
            y: 0,
            width: 3,
            height: 2,
        },
        1024,
    )
    .expect("layout")
    .expect("non-empty");
    assert_eq!(layout.unpadded_bpr, 3);
    assert_eq!(layout.padded_bpr, 256);
    assert_eq!(layout.staging_size, 512);

    let mut padded = vec![0xEE_u8; 512];
    padded[0..3].copy_from_slice(&[10, 20, 30]);
    padded[256..259].copy_from_slice(&[40, 50, 60]);
    assert_eq!(
        unpack_texture_rows(&padded, 2, 3, 256),
        vec![10, 20, 30, 40, 50, 60]
    );
}
