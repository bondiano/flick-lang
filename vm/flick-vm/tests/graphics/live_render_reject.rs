//! Direct native-host live `wgpu` verification that a batch containing a valid
//! clear pass followed by a stale/destroyed-resource pass rejects as `Closed`
//! and submits zero partial GPU work (preserving prior pixels on readback).

use std::time::Duration;
use std::{env, slice, thread};

use flick_core::ir::memory::HostServiceIntrinsic as H;
use flick_vm_core::{Heap, Value};
use flick_vm_host::host::native_host_ops;
use flick_vm_stdlib::host::error_format::record_field;
use flick_vm_stdlib::{HostContext, HostMode, HostServices, eval_host_service};

fn unwrap_ok_dup(heap: &mut Heap, val: &Value) -> Value {
    assert_eq!(heap.tag(val).expect("tag"), "Prelude.Result.Ok");
    let rep = heap.field(val, 0).expect("ok").representation();
    heap.dup(&rep).expect("dup")
}

fn clear_pass(heap: &mut Heap, view: Value, r: f64, g: f64, b: f64, cmds: Value) -> Value {
    let tgt = heap
        .construct(
            "Vm.Graphics.Commands.RenderTarget.TextureViewTarget",
            vec![view],
        )
        .expect("tgt");
    let color = heap.allocate_record(vec![
        ("a".into(), Value::Float(1.0)),
        ("b".into(), Value::Float(b)),
        ("g".into(), Value::Float(g)),
        ("r".into(), Value::Float(r)),
    ]);
    let load = heap
        .construct("Vm.Graphics.Commands.LoadOp.Clear", vec![color])
        .expect("clear");
    let store = heap
        .construct("Vm.Graphics.Commands.StoreOp.Store", vec![])
        .expect("store");
    let ca = heap.allocate_record(vec![
        ("load_op".into(), load),
        ("store_op".into(), store),
        ("target".into(), tgt),
    ]);
    let cas = heap.construct("$list", vec![ca]).expect("cas");
    let no_d = heap.construct("Prelude.Option.None", vec![]).expect("none");
    let desc = heap.allocate_record(vec![
        ("color_attachments".into(), cas),
        ("depth_stencil".into(), no_d),
    ]);
    heap.allocate_record(vec![("commands".into(), cmds), ("descriptor".into(), desc)])
}

fn open_ready_device(
    heap: &mut Heap,
    hooks: &mut HostContext<'_>,
    roots: &mut Vec<Value>,
    require_gpu: bool,
) -> Option<Value> {
    let cfg = heap.allocate_record(vec![
        ("max_buffer_size".into(), Value::Int(16 * 1024 * 1024)),
        ("max_texture_dimension_2d".into(), Value::Int(4096)),
    ]);
    let open_res =
        eval_host_service(heap, H::GraphicsOpen, slice::from_ref(&cfg), hooks).expect("open");
    let dev = unwrap_ok_dup(heap, &open_res);
    roots.extend([cfg, open_res]);

    loop {
        let ready =
            eval_host_service(heap, H::GraphicsReady, slice::from_ref(&dev), hooks).expect("ready");
        if heap.tag(&ready).expect("tag") == "Prelude.Result.Err" {
            let fail = heap.field(heap.field(&ready, 0).expect("e"), 0).expect("f");
            let reason = heap
                .tag(record_field(heap, fail, "reason").expect("r"))
                .expect("t")
                .to_owned();
            roots.extend([ready, dev]);
            if !require_gpu && reason == "Vm.Graphics.Core.Reason.Unavailable" {
                return None;
            }
            panic!("GPU open failed: {reason}");
        }
        let done = matches!(heap.field(&ready, 0).expect("b"), Value::Bool(true));
        heap.drop_value(ready).expect("drop");
        if done {
            return Some(dev);
        }
        thread::sleep(Duration::from_millis(2));
    }
}

fn create_target_and_vb(
    heap: &mut Heap,
    dev: &Value,
    hooks: &mut HostContext<'_>,
    roots: &mut Vec<Value>,
) -> (Value, Value, Value) {
    let fmt = heap
        .construct("Vm.Graphics.Core.TextureFormat.Rgba8Unorm", vec![])
        .expect("fmt");
    let u1 = heap
        .construct("Vm.Graphics.Core.TextureUsage.RenderAttachment", vec![])
        .expect("u1");
    let u2 = heap
        .construct("Vm.Graphics.Core.TextureUsage.TextureCopySrc", vec![])
        .expect("u2");
    let uses = heap.construct("$list", vec![u1, u2]).expect("uses");
    let tdesc = heap.allocate_record(vec![
        ("format".into(), fmt),
        ("height".into(), Value::Int(4)),
        ("mip_level_count".into(), Value::Int(1)),
        ("usage".into(), uses),
        ("width".into(), Value::Int(4)),
    ]);
    let tex_res = eval_host_service(
        heap,
        H::GraphicsTextureCreate,
        &[dev.representation(), tdesc.representation()],
        hooks,
    )
    .expect("tex");
    let tex = unwrap_ok_dup(heap, &tex_res);
    roots.extend([tdesc, tex_res]);

    let none = heap.construct("Prelude.Option.None", vec![]).expect("none");
    let vdesc = heap.allocate_record(vec![
        ("base_mip_level".into(), Value::Int(0)),
        ("mip_level_count".into(), none),
    ]);
    let view_res = eval_host_service(
        heap,
        H::GraphicsTextureViewCreate,
        &[
            dev.representation(),
            tex.representation(),
            vdesc.representation(),
        ],
        hooks,
    )
    .expect("view");
    let view = unwrap_ok_dup(heap, &view_res);
    roots.extend([vdesc, view_res]);

    let bu = heap
        .construct("Vm.Graphics.Core.BufferUsage.BufferVertex", vec![])
        .expect("bu");
    let bus = heap.construct("$list", vec![bu]).expect("bus");
    let bdesc = heap.allocate_record(vec![("size".into(), Value::Int(16)), ("usage".into(), bus)]);
    let vb_res = eval_host_service(
        heap,
        H::GraphicsBufferCreate,
        &[dev.representation(), bdesc.representation()],
        hooks,
    )
    .expect("vb");
    let vb = unwrap_ok_dup(heap, &vb_res);
    roots.extend([bdesc, vb_res]);
    (tex, view, vb)
}

fn read_back_target(
    heap: &mut Heap,
    dev: &Value,
    tex: &Value,
    hooks: &mut HostContext<'_>,
    roots: &mut Vec<Value>,
) -> Vec<u8> {
    let region = heap.allocate_record(vec![
        ("height".into(), Value::Int(4)),
        ("mip_level".into(), Value::Int(0)),
        ("width".into(), Value::Int(4)),
        ("x".into(), Value::Int(0)),
        ("y".into(), Value::Int(0)),
    ]);
    let rb_res = eval_host_service(
        heap,
        H::GraphicsTextureRead,
        &[
            dev.representation(),
            tex.representation(),
            region.representation(),
        ],
        hooks,
    )
    .expect("read");
    let rb = unwrap_ok_dup(heap, &rb_res);
    roots.extend([region, rb_res]);
    let pixels = loop {
        let poll = eval_host_service(heap, H::GraphicsReadbackPoll, slice::from_ref(&rb), hooks)
            .expect("poll");
        let opt = heap.field(&poll, 0).expect("opt");
        if heap.tag(opt).expect("t") == "Prelude.Option.Some" {
            let bytes = heap
                .bytes(heap.field(opt, 0).expect("b"))
                .expect("bytes")
                .to_vec();
            heap.drop_value(poll).expect("drop");
            break bytes;
        }
        heap.drop_value(poll).expect("drop");
        thread::sleep(Duration::from_millis(1));
    };
    roots.push(rb);
    pixels
}

fn build_stale_batch(heap: &mut Heap, dev: &Value, view: &Value, vb: &Value) -> Value {
    let empty2 = heap.construct("$list", vec![]).expect("empty");
    let v_d2 = heap.dup(view).expect("dup");
    let red_pass = clear_pass(heap, v_d2, 1.0, 0.0, 0.0, empty2);
    let no_sz = heap.construct("Prelude.Option.None", vec![]).expect("none");
    let slice_rec = heap.allocate_record(vec![
        ("offset".into(), Value::Int(0)),
        ("size".into(), no_sz),
    ]);
    let vb_dup = heap.dup(vb).expect("dup");
    let svb_rec = heap.allocate_record(vec![
        ("buffer".into(), vb_dup),
        ("slice".into(), slice_rec),
        ("slot".into(), Value::Int(0)),
    ]);
    let svb_cmd = heap
        .construct(
            "Vm.Graphics.Commands.RecordedCommand.CmdSetVertexBuffer",
            vec![svb_rec],
        )
        .expect("cmd");
    let cmds2 = heap.construct("$list", vec![svb_cmd]).expect("cmds2");
    let v_d3 = heap.dup(view).expect("dup");
    let stale_pass = clear_pass(heap, v_d3, 0.0, 0.0, 1.0, cmds2);
    let bad_list = heap
        .construct("$list", vec![red_pass, stale_pass])
        .expect("bad_list");
    let dev_d2 = heap.dup(dev).expect("dup");
    let cb_bad = heap.allocate_record(vec![("device".into(), dev_d2), ("passes".into(), bad_list)]);
    heap.construct("$list", vec![cb_bad]).expect("b2")
}

#[test]
fn live_wgpu_rejected_stale_resource_batch_submits_zero_partial_work() {
    let require_gpu = env::var_os("FLICK_TEST_GPU").is_some();
    let mut heap = Heap::new();
    let mut services = HostServices::with_ops(native_host_ops());
    let mut fuel = u64::MAX;
    let mut stdout = String::new();
    let mut hooks = HostContext::new(&mut fuel, HostMode::LiveOs, &mut stdout)
        .with_host_services(&mut services);
    let mut roots: Vec<Value> = Vec::new();

    let Some(dev) = open_ready_device(&mut heap, &mut hooks, &mut roots, require_gpu) else {
        heap.drop_values(roots).expect("drop");
        heap.finish().expect("clean");
        return;
    };

    let q_res = eval_host_service(
        &mut heap,
        H::GraphicsQueue,
        slice::from_ref(&dev),
        &mut hooks,
    )
    .expect("queue");
    let queue = unwrap_ok_dup(&mut heap, &q_res);
    roots.push(q_res);

    let (tex, view, vb) = create_target_and_vb(&mut heap, &dev, &mut hooks, &mut roots);

    // 1. Clear target to green [0, 255, 0, 255].
    let empty1 = heap.construct("$list", vec![]).expect("empty");
    let v_d1 = heap.dup(&view).expect("dup");
    let green_pass = clear_pass(&mut heap, v_d1, 0.0, 1.0, 0.0, empty1);
    let green_list = heap.construct("$list", vec![green_pass]).expect("ps");
    let dev_d1 = heap.dup(&dev).expect("dup");
    let cb_green = heap.allocate_record(vec![
        ("device".into(), dev_d1),
        ("passes".into(), green_list),
    ]);
    let batch1 = heap.construct("$list", vec![cb_green]).expect("b1");
    let sub1 = eval_host_service(
        &mut heap,
        H::GraphicsQueueSubmit,
        &[queue.representation(), batch1.representation()],
        &mut hooks,
    )
    .expect("submit green");
    assert_eq!(heap.tag(&sub1).expect("ok"), "Prelude.Result.Ok");
    roots.extend([batch1, sub1]);

    // 2. Destroy vb, then submit [clear to red, bind destroyed vb]. Must reject as Closed!
    eval_host_service(
        &mut heap,
        H::GraphicsBufferDestroy,
        slice::from_ref(&vb),
        &mut hooks,
    )
    .expect("destroy vb");
    let batch2 = build_stale_batch(&mut heap, &dev, &view, &vb);
    let sub2 = eval_host_service(
        &mut heap,
        H::GraphicsQueueSubmit,
        &[queue.representation(), batch2.representation()],
        &mut hooks,
    )
    .expect("submit bad");
    assert_eq!(heap.tag(&sub2).expect("err"), "Prelude.Result.Err");
    let fail = heap.field(heap.field(&sub2, 0).expect("e"), 0).expect("f");
    assert_eq!(
        heap.tag(record_field(&heap, fail, "reason").expect("r"))
            .expect("t"),
        "Vm.Graphics.Core.Reason.Closed"
    );
    roots.extend([batch2, sub2]);

    // 3. Read back target texture: must STILL be green [0, 255, 0, 255] (zero partial red clear).
    let pixels = read_back_target(&mut heap, &dev, &tex, &mut hooks, &mut roots);
    assert_eq!(
        &pixels[0..4],
        &[0, 255, 0, 255],
        "rejected batch must not execute partial clear"
    );

    eval_host_service(
        &mut heap,
        H::GraphicsClose,
        slice::from_ref(&dev),
        &mut hooks,
    )
    .expect("close");
    roots.extend([dev, queue, tex, view, vb]);
    heap.drop_values(roots).expect("drop");
    heap.finish().expect("no leaks");
}
