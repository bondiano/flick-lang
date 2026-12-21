//! Conversion at the VM boundary. No heap values cross the event loop.
use flick_core::ir::Lit;
use flick_vm_core::{Error, Heap, Value};

use super::super::error_map::{
    expect_float, expect_int, opt_none, opt_some, record_field, vec_to_string_list,
};
use super::Failure;
use super::input::Event;

#[derive(Debug)]
pub(super) struct Config {
    pub title: String,
    pub size: (u32, u32),
    pub capacity: usize,
}

impl Config {
    pub fn read(heap: &Heap, value: &Value) -> Result<Self, Failure> {
        let invalid = || Failure::new("Invalid", "invalid window configuration");
        let positive = |name| {
            record_field(heap, value, name)
                .and_then(expect_int)
                .ok()
                .filter(|n| *n > 0)
                .map(i32::unsigned_abs)
                .ok_or_else(invalid)
        };
        let title = record_field(heap, value, "title")
            .and_then(|v| heap.string(v))
            .map_err(|_| invalid())?;
        let capacity = positive("queue_capacity")?;
        let size = (positive("width")?, positive("height")?);
        if capacity > 4096
            || title.len() > 4096
            || title.contains('\0')
            || size.0.max(size.1) > 16384
        {
            return Err(invalid());
        }
        Ok(Self {
            title: title.to_owned(),
            size,
            capacity: capacity as usize,
        })
    }
}

pub(super) fn color(heap: &Heap, value: &Value) -> Result<wgpu::Color, Failure> {
    let component = |name| {
        record_field(heap, value, name)
            .and_then(expect_float)
            .ok()
            .filter(|v| (0.0..=1.0).contains(v))
            .ok_or_else(|| Failure::new("Invalid", format!("invalid color component {name}")))
    };
    Ok(wgpu::Color {
        r: component("r")?,
        g: component("g")?,
        b: component("b")?,
        a: component("a")?,
    })
}

pub(super) fn texture_format_tag(format: wgpu::TextureFormat) -> Result<&'static str, Failure> {
    match format {
        wgpu::TextureFormat::Rgba8Unorm => Ok("Vm.Graphics.Core.TextureFormat.Rgba8Unorm"),
        wgpu::TextureFormat::Rgba8UnormSrgb => Ok("Vm.Graphics.Core.TextureFormat.Rgba8UnormSrgb"),
        wgpu::TextureFormat::Bgra8Unorm => Ok("Vm.Graphics.Core.TextureFormat.Bgra8Unorm"),
        wgpu::TextureFormat::Bgra8UnormSrgb => Ok("Vm.Graphics.Core.TextureFormat.Bgra8UnormSrgb"),
        wgpu::TextureFormat::R8Unorm => Ok("Vm.Graphics.Core.TextureFormat.R8Unorm"),
        wgpu::TextureFormat::Depth24Plus => Ok("Vm.Graphics.Core.TextureFormat.Depth24Plus"),
        other => Err(Failure::new(
            "Unsupported",
            format!("unsupported window surface format {other:?}"),
        )),
    }
}

pub(super) fn event(heap: &mut Heap, event: Option<Event>) -> Result<Value, Error> {
    let Some(event) = event else {
        return opt_none(heap);
    };
    let (tag, fields) = match event {
        Event::KeyDown(key, repeat) => (
            "KeyDown",
            vec![heap.literal(&Lit::String(key))?, Value::Bool(repeat)],
        ),
        Event::KeyUp(key) => ("KeyUp", vec![heap.literal(&Lit::String(key))?]),
        Event::PointerMove(x, y) => ("PointerMove", vec![Value::Float(x), Value::Float(y)]),
        Event::PointerDown(key) => ("PointerDown", vec![heap.literal(&Lit::String(key))?]),
        Event::PointerUp(key) => ("PointerUp", vec![heap.literal(&Lit::String(key))?]),
        Event::Resized(w, h) => (
            "Resized",
            vec![
                Value::Int(i32::try_from(w).map_err(|_| Error::ExpectedInt)?),
                Value::Int(i32::try_from(h).map_err(|_| Error::ExpectedInt)?),
            ],
        ),
        Event::ScaleChanged(scale) => ("ScaleChanged", vec![Value::Float(scale)]),
        Event::CloseRequested => ("CloseRequested", vec![]),
        Event::Redraw => ("Redraw", vec![]),
        Event::Overflow { keys, buttons } => {
            let keys = vec_to_string_list(heap, keys)?;
            let buttons = match vec_to_string_list(heap, buttons) {
                Ok(value) => value,
                Err(error) => {
                    heap.drop_value(keys)?;
                    return Err(error);
                }
            };
            let snapshot =
                heap.allocate_record(vec![("buttons".into(), buttons), ("keys".into(), keys)]);
            ("Overflow", vec![snapshot])
        }
    };
    let value = heap.construct(&format!("Vm.Input.Event.{tag}"), fields)?;
    opt_some(heap, value)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn invalid_configurations_and_colors_fail_before_display_access() {
        let mut heap = Heap::new();
        for (capacity, width, title) in
            [(0, 1, ""), (4097, 1, ""), (1, -1, ""), (1, 1, "bad\0title")]
        {
            let title = heap.literal(&Lit::String(title.to_owned())).expect("title");
            let config = heap.allocate_record(vec![
                ("height".into(), Value::Int(1)),
                ("queue_capacity".into(), Value::Int(capacity)),
                ("title".into(), title),
                ("width".into(), Value::Int(width)),
            ]);
            assert_eq!(
                Config::read(&heap, &config)
                    .expect_err("invalid config")
                    .reason,
                "Invalid"
            );
            heap.drop_value(config).expect("config");
        }
        for r in [-0.01, 1.01, f64::NAN, f64::INFINITY] {
            let bad = heap.allocate_record(vec![
                ("a".into(), Value::Float(1.0)),
                ("b".into(), Value::Float(1.0)),
                ("g".into(), Value::Float(1.0)),
                ("r".into(), Value::Float(r)),
            ]);
            assert_eq!(color(&heap, &bad).expect_err("color").reason, "Invalid");
            heap.drop_value(bad).expect("drop");
        }
        heap.finish().expect("leak");
    }

    #[test]
    fn surface_texture_format_maps_supported_formats_and_rejects_unsupported() {
        assert_eq!(
            texture_format_tag(wgpu::TextureFormat::Bgra8UnormSrgb).expect("bgra8 srgb"),
            "Vm.Graphics.Core.TextureFormat.Bgra8UnormSrgb"
        );
        assert_eq!(
            texture_format_tag(wgpu::TextureFormat::Rgba8Unorm).expect("rgba8"),
            "Vm.Graphics.Core.TextureFormat.Rgba8Unorm"
        );
        assert_eq!(
            texture_format_tag(wgpu::TextureFormat::Rgb10a2Unorm)
                .expect_err("hdr unsupported")
                .reason,
            "Unsupported"
        );
    }
}
