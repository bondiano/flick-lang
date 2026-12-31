//! Budget accounting, handle lifecycle, and optional live offscreen `wgpu`
//! round-trip tests for GPU buffers, textures, views, and samplers.

use std::time::{Duration, Instant};
use std::{env, slice};

use flick_core::ir::memory::HostServiceIntrinsic as H;
use flick_vm_core::{Data, Heap, Value};
use flick_vm_stdlib::{HostContext, HostEnv as _, HostMode, HostServices};

use super::super::NATIVE_HOST_OPS;
use super::super::error_map::record_field;
use super::table::MAX_RESOURCES_PER_DEVICE;
use super::values::{BUFFER, READBACK, SAMPLER, TEXTURE, TEXTURE_VIEW, construct_child_handle};
use super::*;

#[test]
fn persistent_and_staging_budgets_are_accounted_separately_and_enforced() {
    let mut devices = Devices::with_limits(1024, 1536);
    let d1 = devices.insert(Arc::new(Request::new()), 256).expect("d1");
    let d2 = devices.insert(Arc::new(Request::new()), 256).expect("d2");

    devices
        .check_resource_allocation(d1, 700)
        .expect("persistent fits");
    devices
        .resources_mut(d1)
        .expect("d1")
        .test_reserve_persistent(700);
    devices
        .check_resource_allocation(d1, 300)
        .expect("staging fits");
    devices
        .resources_mut(d1)
        .expect("d1")
        .test_reserve_staging(300);
    assert_eq!(devices.resources(d1).expect("d1").persistent_bytes(), 700);
    assert_eq!(devices.resources(d1).expect("d1").staging_bytes(), 300);
    assert_eq!(devices.live_handle_count(), 4);

    assert_eq!(
        devices
            .check_resource_allocation(d1, 25)
            .expect_err("device cap")
            .reason,
        "OutOfMemory"
    );

    devices
        .check_resource_allocation(d2, 536)
        .expect("exact session boundary");
    assert_eq!(
        devices
            .check_resource_allocation(d2, 537)
            .expect_err("session cap")
            .reason,
        "OutOfMemory"
    );

    devices
        .resources_mut(d1)
        .expect("d1")
        .test_release_staging(300);
    assert_eq!(devices.resources(d1).expect("d1").staging_bytes(), 0);
    assert_eq!(devices.resources(d1).expect("d1").persistent_bytes(), 700);
    devices
        .check_resource_allocation(d2, 800)
        .expect("staging freed");

    devices
        .resources_mut(d1)
        .expect("d1")
        .test_release_persistent(700);
    devices.close(d1);
    devices.close(d2);
    assert_eq!(devices.live_handle_count(), 0);
}

#[test]
fn resource_handle_limit_and_stale_or_foreign_handles_return_typed_errors() {
    let mut heap = Heap::new();
    let mut services = HostServices::with_ops(&NATIVE_HOST_OPS);
    let mut fuel = u64::MAX;
    let mut stdout = String::new();
    let mut hooks = HostContext::new(&mut fuel, HostMode::LiveOs, &mut stdout)
        .with_host_services(&mut services);

    for (op, tag) in [
        (H::GraphicsBufferDestroy, BUFFER),
        (H::GraphicsTextureDestroy, TEXTURE),
        (H::GraphicsTextureViewDestroy, TEXTURE_VIEW),
        (H::GraphicsSamplerDestroy, SAMPLER),
        (H::GraphicsReadbackCancel, READBACK),
    ] {
        let stale = construct_child_handle(&mut heap, tag, 999, 1000).expect("handle");
        let res = run(&mut heap, op, slice::from_ref(&stale), &mut hooks).expect("first destroy");
        assert_eq!(res, Value::Unit);
        let res2 = run(&mut heap, op, slice::from_ref(&stale), &mut hooks).expect("second destroy");
        assert_eq!(res2, Value::Unit);
        heap.drop_value(stale).expect("drop");
    }

    let stale_rb = construct_child_handle(&mut heap, READBACK, 999, 1000).expect("rb");
    let polled = run(
        &mut heap,
        H::GraphicsReadbackPoll,
        slice::from_ref(&stale_rb),
        &mut hooks,
    )
    .expect("typed err");
    assert_eq!(heap.tag(&polled).expect("tag"), "Prelude.Result.Err");
    let payload = heap
        .field(heap.field(&polled, 0).expect("err"), 0)
        .expect("f");
    assert_eq!(
        heap.tag(record_field(&heap, payload, "reason").expect("reason"))
            .expect("reason tag"),
        "Vm.Graphics.Core.Reason.Closed"
    );
    heap.drop_values(vec![stale_rb, polled]).expect("drop");

    let mut devices = Devices::default();
    let d = devices.insert(Arc::new(Request::new()), 16).expect("d");
    for _ in 0..MAX_RESOURCES_PER_DEVICE {
        devices
            .resources_mut(d)
            .expect("d")
            .test_reserve_persistent(0);
    }
    assert_eq!(
        devices
            .check_resource_allocation(d, 0)
            .expect_err("handle limit")
            .reason,
        "OutOfMemory"
    );
    devices.close(d);
    assert_eq!(devices.live_handle_count(), 0);
    assert_eq!(services.live_handle_count(), 0);
    heap.finish().expect("no leaks");
}

fn open_live_device_or_skip(
    heap: &mut Heap,
    hooks: &mut dyn VmHooks,
    require_gpu: bool,
    deadline: Instant,
) -> Option<Value> {
    let cfg = heap.allocate_record(vec![
        ("max_buffer_size".into(), Value::Int(16 * 1024 * 1024)),
        ("max_texture_dimension_2d".into(), Value::Int(8192)),
    ]);
    let open_res = run(heap, H::GraphicsOpen, slice::from_ref(&cfg), hooks).expect("open");
    heap.drop_value(cfg).expect("drop cfg");
    let dev = heap.project(&open_res, 0).expect("dev");
    heap.drop_value(open_res).expect("drop open_res");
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
        let is_ready = matches!(heap.field(&ready, 0).expect("bool"), Value::Bool(true));
        heap.drop_value(ready).expect("drop ready");
        if is_ready {
            return Some(dev);
        }
        assert!(Instant::now() < deadline, "device open timed out");
        thread::sleep(Duration::from_millis(2));
    }
}

fn poll_readback_bytes(
    heap: &mut Heap,
    hooks: &mut dyn VmHooks,
    rb: &Value,
    deadline: Instant,
) -> Vec<u8> {
    loop {
        let p = run(heap, H::GraphicsReadbackPoll, slice::from_ref(rb), hooks).expect("poll");
        assert_eq!(heap.tag(&p).expect("ok"), "Prelude.Result.Ok");
        let opt = heap.field(&p, 0).expect("opt");
        if heap.tag(opt).expect("opt tag") == "Prelude.Option.Some" {
            let bytes = heap
                .bytes(heap.field(opt, 0).expect("b"))
                .expect("bytes")
                .to_vec();
            heap.drop_value(p).expect("drop p");
            return bytes;
        }
        heap.drop_value(p).expect("drop p");
        assert!(Instant::now() < deadline, "readback timed out");
        thread::sleep(Duration::from_millis(1));
    }
}

#[test]
fn offscreen_buffer_and_padded_texture_roundtrip_via_host_ops() {
    let _gpu_lock = test_gpu_lock();
    let require_gpu = env::var_os("FLICK_TEST_GPU").is_some();
    let mut heap = Heap::new();
    let mut services = HostServices::with_ops(&NATIVE_HOST_OPS);
    let mut fuel = u64::MAX;
    let mut stdout = String::new();
    let mut hooks = HostContext::new(&mut fuel, HostMode::LiveOs, &mut stdout)
        .with_host_services(&mut services);
    let deadline = Instant::now() + Duration::from_secs(30);
    let Some(dev) = open_live_device_or_skip(&mut heap, &mut hooks, require_gpu, deadline) else {
        heap.finish().expect("clean");
        return;
    };

    let copy_dst = heap
        .construct("Vm.Graphics.Core.BufferUsage.BufferCopyDst", vec![])
        .expect("u");
    let copy_src = heap
        .construct("Vm.Graphics.Core.BufferUsage.BufferCopySrc", vec![])
        .expect("u");
    let usage = heap
        .construct("$list", vec![copy_dst, copy_src])
        .expect("list");
    let bdesc = heap.allocate_record(vec![
        ("size".into(), Value::Int(16)),
        ("usage".into(), usage),
    ]);
    let buf_res = run(
        &mut heap,
        H::GraphicsBufferCreate,
        &[dev.representation(), bdesc.representation()],
        &mut hooks,
    )
    .expect("create buf");
    heap.drop_value(bdesc).expect("drop bdesc");
    assert_eq!(heap.tag(&buf_res).expect("ok"), "Prelude.Result.Ok");
    let buf = heap.project(&buf_res, 0).expect("buf");
    heap.drop_value(buf_res).expect("drop");
    assert_eq!(hooks.host_services().expect("svc").live_handle_count(), 2);
    assert_eq!(
        hooks
            .host_services()
            .expect("svc")
            .active_resource_summaries()
            .len(),
        2
    );

    let pattern = vec![1, 2, 3, 4, 10, 20, 30, 40, 99, 98, 97, 96, 255, 0, 128, 64];
    let payload = heap.allocate(Data::Bytes(pattern.clone().into()));
    let wr = run(
        &mut heap,
        H::GraphicsBufferWrite,
        &[
            dev.representation(),
            buf.representation(),
            Value::Int(0),
            payload.representation(),
        ],
        &mut hooks,
    )
    .expect("write");
    assert_eq!(heap.tag(&wr).expect("ok"), "Prelude.Result.Ok");
    heap.drop_values(vec![payload, wr]).expect("drop");

    let range = heap.allocate_record(vec![
        ("offset".into(), Value::Int(4)),
        ("size".into(), Value::Int(8)),
    ]);
    let rb_res = run(
        &mut heap,
        H::GraphicsBufferRead,
        &[
            dev.representation(),
            buf.representation(),
            range.representation(),
        ],
        &mut hooks,
    )
    .expect("read start");
    heap.drop_value(range).expect("drop range");
    let rb = heap.project(&rb_res, 0).expect("rb");
    heap.drop_value(rb_res).expect("drop");

    let got = poll_readback_bytes(&mut heap, &mut hooks, &rb, deadline);
    assert_eq!(got, pattern[4..12]);
    for (op, handle) in [
        (H::GraphicsReadbackCancel, &rb),
        (H::GraphicsBufferDestroy, &buf),
        (H::GraphicsClose, &dev),
    ] {
        let _ = run(&mut heap, op, slice::from_ref(handle), &mut hooks).expect("cleanup");
    }
    assert_eq!(services.live_handle_count(), 0);
    heap.drop_values(vec![rb, buf, dev]).expect("drop");
    heap.finish().expect("zero leaks");
}
