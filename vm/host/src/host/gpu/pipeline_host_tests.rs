//! Host handle lifecycle and optional live offscreen `wgpu` shader compilation
//! and failure recovery tests.

use std::time::{Duration, Instant};
use std::{env, slice, thread};

use flick_core::ir::Lit;
use flick_core::ir::memory::HostServiceIntrinsic as H;
use flick_vm_core::{Heap, Value};
use flick_vm_stdlib::{HostContext, HostEnv as _, HostMode, HostServices};

use super::super::NATIVE_HOST_OPS;
use super::super::error_map::record_field;
use super::binding_values::{
    BIND_GROUP, BIND_GROUP_LAYOUT, PIPELINE_LAYOUT, RENDER_PIPELINE, SHADER_MODULE,
};
use super::values::construct_child_handle;
use super::{VmHooks, run};

#[test]
fn stale_pipeline_resource_destroys_are_idempotent_and_leave_zero_handles() {
    let mut heap = Heap::new();
    let mut services = HostServices::with_ops(&NATIVE_HOST_OPS);
    let mut fuel = u64::MAX;
    let mut stdout = String::new();
    let mut hooks = HostContext::new(&mut fuel, HostMode::LiveOs, &mut stdout)
        .with_host_services(&mut services);
    for (op, tag) in [
        (H::GraphicsShaderModuleDestroy, SHADER_MODULE),
        (H::GraphicsBindGroupLayoutDestroy, BIND_GROUP_LAYOUT),
        (H::GraphicsPipelineLayoutDestroy, PIPELINE_LAYOUT),
        (H::GraphicsBindGroupDestroy, BIND_GROUP),
        (H::GraphicsRenderPipelineDestroy, RENDER_PIPELINE),
    ] {
        let stale = construct_child_handle(&mut heap, tag, 999, 1000).expect("handle");
        assert_eq!(
            run(&mut heap, op, slice::from_ref(&stale), &mut hooks).expect("first"),
            Value::Unit
        );
        assert_eq!(
            run(&mut heap, op, slice::from_ref(&stale), &mut hooks).expect("second"),
            Value::Unit
        );
        heap.drop_value(stale).expect("drop");
    }
    assert_eq!(services.live_handle_count(), 0);
    heap.finish().expect("no leaks");
}

fn open_device_or_skip(
    heap: &mut Heap,
    hooks: &mut dyn VmHooks,
    require_gpu: bool,
    deadline: Instant,
) -> Option<Value> {
    let cfg = heap.allocate_record(vec![
        ("max_buffer_size".into(), Value::Int(16 * 1024 * 1024)),
        ("max_texture_dimension_2d".into(), Value::Int(8192)),
    ]);
    let open = run(heap, H::GraphicsOpen, slice::from_ref(&cfg), hooks).expect("open");
    heap.drop_value(cfg).expect("drop cfg");
    let dev = heap.project(&open, 0).expect("dev");
    heap.drop_value(open).expect("drop open");
    loop {
        let ready = run(heap, H::GraphicsReady, slice::from_ref(&dev), hooks).expect("ready");
        if heap.tag(&ready).expect("tag") == "Prelude.Result.Err" {
            let reason = heap
                .tag(
                    record_field(
                        heap,
                        heap.field(heap.field(&ready, 0).expect("e"), 0).expect("f"),
                        "reason",
                    )
                    .expect("r"),
                )
                .expect("tag")
                .to_owned();
            heap.drop_values(vec![ready, dev]).expect("drop");
            if !require_gpu && reason == "Vm.Graphics.Core.Reason.Unavailable" {
                return None;
            }
            panic!("GPU adapter unavailable: {reason}");
        }
        let is_ready = matches!(heap.field(&ready, 0).expect("b"), Value::Bool(true));
        heap.drop_value(ready).expect("drop");
        if is_ready {
            return Some(dev);
        }
        assert!(Instant::now() < deadline, "device open timed out");
        thread::sleep(Duration::from_millis(2));
    }
}

fn create_empty_layouts_and_group(
    heap: &mut Heap,
    hooks: &mut dyn VmHooks,
    dev: &Value,
) -> (Value, Value, Value) {
    let empty_entries = heap.construct("$list", vec![]).expect("list");
    let layout_label = heap.literal(&Lit::String("bgl".into())).expect("label");
    let layout_desc = heap.allocate_record(vec![
        ("entries".into(), empty_entries),
        ("label".into(), layout_label),
    ]);
    let layout_res = run(
        heap,
        H::GraphicsBindGroupLayoutCreate,
        &[dev.representation(), layout_desc.representation()],
        hooks,
    )
    .expect("bgl");
    heap.drop_value(layout_desc).expect("drop");
    assert_eq!(heap.tag(&layout_res).expect("ok"), "Prelude.Result.Ok");
    let layout = heap.project(&layout_res, 0).expect("bgl");
    heap.drop_value(layout_res).expect("drop");

    let layout_for_list = heap.dup(&layout).expect("dup");
    let layout_list = heap
        .construct("$list", vec![layout_for_list])
        .expect("list");
    let pl_label = heap.literal(&Lit::String("pl".into())).expect("label");
    let pl_desc = heap.allocate_record(vec![
        ("bind_group_layouts".into(), layout_list),
        ("label".into(), pl_label),
    ]);
    let pl_res = run(
        heap,
        H::GraphicsPipelineLayoutCreate,
        &[dev.representation(), pl_desc.representation()],
        hooks,
    )
    .expect("pl");
    heap.drop_value(pl_desc).expect("drop");
    assert_eq!(heap.tag(&pl_res).expect("ok"), "Prelude.Result.Ok");
    let pipeline_layout = heap.project(&pl_res, 0).expect("pl");
    heap.drop_value(pl_res).expect("drop");

    let group_entries = heap.construct("$list", vec![]).expect("list");
    let group_label = heap.literal(&Lit::String("bg".into())).expect("label");
    let layout_for_group = heap.dup(&layout).expect("dup");
    let group_desc = heap.allocate_record(vec![
        ("entries".into(), group_entries),
        ("label".into(), group_label),
        ("layout".into(), layout_for_group),
    ]);
    let group_res = run(
        heap,
        H::GraphicsBindGroupCreate,
        &[dev.representation(), group_desc.representation()],
        hooks,
    )
    .expect("bg");
    heap.drop_value(group_desc).expect("drop");
    assert_eq!(heap.tag(&group_res).expect("ok"), "Prelude.Result.Ok");
    let group = heap.project(&group_res, 0).expect("bg");
    heap.drop_value(group_res).expect("drop");
    (layout, pipeline_layout, group)
}

fn call_create_shader(
    heap: &mut Heap,
    hooks: &mut dyn VmHooks,
    dev: &Value,
    label: &str,
    source: &str,
) -> Value {
    let label_v = heap.literal(&Lit::String(label.to_owned())).expect("label");
    let src_v = heap.literal(&Lit::String(source.to_owned())).expect("src");
    let desc = heap.allocate_record(vec![("label".into(), label_v), ("source".into(), src_v)]);
    let res = run(
        heap,
        H::GraphicsShaderModuleCreate,
        &[dev.representation(), desc.representation()],
        hooks,
    )
    .expect("shader op");
    heap.drop_value(desc).expect("drop");
    res
}

#[test]
fn offscreen_shader_validation_preserves_label_and_recovers_for_valid_shader() {
    let _gpu_lock = super::test_gpu_lock();
    let require_gpu = env::var_os("FLICK_TEST_GPU").is_some();
    let mut heap = Heap::new();
    let mut services = HostServices::with_ops(&NATIVE_HOST_OPS);
    let mut fuel = u64::MAX;
    let mut stdout = String::new();
    let mut hooks = HostContext::new(&mut fuel, HostMode::LiveOs, &mut stdout)
        .with_host_services(&mut services);
    let deadline = Instant::now() + Duration::from_secs(30);
    let Some(dev) = open_device_or_skip(&mut heap, &mut hooks, require_gpu, deadline) else {
        heap.finish().expect("clean");
        return;
    };

    let err_res = call_create_shader(
        &mut heap,
        &mut hooks,
        &dev,
        "broken_quad.wgsl",
        "@vertex fn vs() -> vec4<f32> { broken }",
    );
    assert_eq!(heap.tag(&err_res).expect("err"), "Prelude.Result.Err");
    let payload = heap
        .field(heap.field(&err_res, 0).expect("e"), 0)
        .expect("f");
    assert_eq!(
        heap.tag(record_field(&heap, payload, "reason").expect("r"))
            .expect("reason"),
        "Vm.Graphics.Core.Reason.Invalid"
    );
    let msg = heap
        .string(record_field(&heap, payload, "message").expect("m"))
        .expect("msg")
        .to_owned();
    assert!(
        msg.contains("broken_quad.wgsl"),
        "expected shader label in diagnostic: {msg}"
    );
    assert!(
        msg.contains("wgsl:1:") || msg.contains("1:"),
        "expected source line/column location in diagnostic: {msg}"
    );
    heap.drop_value(err_res).expect("drop");
    assert_eq!(hooks.host_services().expect("svc").live_handle_count(), 1);

    let ok_res = call_create_shader(
        &mut heap,
        &mut hooks,
        &dev,
        "tri.wgsl",
        "@vertex fn vs(@builtin(vertex_index) i: u32) -> @builtin(position) vec4<f32> { return vec4<f32>(0.0, 0.0, 0.0, 1.0); }\n@fragment fn fs() -> @location(0) vec4<f32> { return vec4<f32>(1.0, 0.0, 0.0, 1.0); }",
    );
    assert_eq!(heap.tag(&ok_res).expect("ok"), "Prelude.Result.Ok");
    let shader = heap.project(&ok_res, 0).expect("shader");
    heap.drop_value(ok_res).expect("drop");
    let (layout, pipeline_layout, group) =
        create_empty_layouts_and_group(&mut heap, &mut hooks, &dev);

    let summaries = hooks
        .host_services()
        .expect("svc")
        .active_resource_summaries();
    for expected_kind in [
        "Vm.Graphics.Device",
        "Vm.Graphics.ShaderModule",
        "Vm.Graphics.BindGroupLayout",
        "Vm.Graphics.PipelineLayout",
        "Vm.Graphics.BindGroup",
    ] {
        assert!(
            summaries.iter().any(|(_, kind, _)| kind == expected_kind),
            "missing summary for {expected_kind}: {summaries:?}"
        );
    }
    assert_eq!(hooks.host_services().expect("svc").live_handle_count(), 5);

    let _ = run(
        &mut heap,
        H::GraphicsClose,
        slice::from_ref(&dev),
        &mut hooks,
    )
    .expect("close dev");
    assert_eq!(services.live_handle_count(), 0);
    heap.drop_values(vec![group, pipeline_layout, layout, shader, dev])
        .expect("drop");
    heap.finish().expect("zero leaks");
}
