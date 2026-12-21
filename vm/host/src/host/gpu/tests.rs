use std::time::{Duration, Instant};
use std::{env, slice};

use super::super::error_map::record_field;
use super::*;

fn pending(table: &mut Devices, bytes: u64) -> (i64, Arc<Request>) {
    let send = Arc::new(Request::new());
    let id = table.insert(send.clone(), bytes).expect("reserve");
    (id, send)
}

#[test]
fn tickets_are_local_and_retired_generations_cannot_be_reused() {
    let mut a = Devices::default();
    let mut b = Devices::default();
    let (id, completion) = pending(&mut a, 512);
    let (other, _) = pending(&mut b, 512);
    assert_ne!(id, other);
    assert_eq!(a.ready(other).expect_err("wrong session").reason, "Closed");
    assert!(!a.ready(id).expect("pending"));
    a.close(id);
    a.close(id);
    assert_eq!(a.live_handle_count(), 0);
    assert_eq!(a.get(id).expect_err("closed").reason, "Closed");
    let (new, replacement) = pending(&mut a, 512);
    assert_ne!(id, new);
    drop(completion);
    a.reap();
    assert_eq!(a.live_handle_count(), 1);
    assert_eq!(a.get(id).expect_err("retired").reason, "Closed");
    assert!(!a.ready(new).expect("replacement pending"));
    drop(a);
    assert_eq!(Arc::strong_count(&replacement), 1);
}

#[test]
fn cancellation_keeps_pending_requests_charged_until_completion() {
    let mut table = Devices::default();
    let (a, worker) = pending(&mut table, MAX_DEVICE_BYTES);
    let (_, _b) = pending(&mut table, MAX_DEVICE_BYTES);
    table.close(a);
    assert_eq!(
        table.check_budget(1).expect_err("storage").reason,
        "OutOfMemory"
    );
    assert_eq!(
        Arc::strong_count(&worker),
        1,
        "cancelled request must not retain a late result"
    );
    drop(worker);
    table.reap();
    table.check_budget(1).expect("reclaimed after cancellation");
    let mut workers = Vec::new();
    for _ in 1..MAX_DEVICES {
        workers.push(pending(&mut table, 1));
    }
    assert_eq!(
        table.check_budget(1).expect_err("slots").reason,
        "OutOfMemory"
    );
}

#[test]
fn a_failed_open_preserves_the_typed_reason_and_scope_cleanup() {
    let mut table = Devices::default();
    for reason in [
        "Unavailable",
        "Lost",
        "Invalid",
        "Unsupported",
        "OutOfMemory",
    ] {
        let (id, worker) = pending(&mut table, 1);
        worker
            .set(Err(Failure::new(reason, "injected")))
            .expect("send");
        assert_eq!(table.ready(id).expect_err("open failed").reason, reason);
        assert_eq!(table.ready(id).expect_err("still failed").reason, reason);
        table.close(id);
        assert_eq!(table.live_handle_count(), 0);
    }
}

#[test]
fn negative_and_oversized_limits_are_rejected_before_probe() {
    assert_eq!(limits(-1, 0).expect_err("negative").reason, "Invalid");
    assert_eq!(limits(0, -1).expect_err("negative").reason, "Invalid");
    assert_eq!(
        limits(0, i32::MAX).expect_err("over budget").reason,
        "OutOfMemory"
    );
    let defaults = limits(0, 0).expect("defaults");
    assert_eq!(defaults.max_buffer_size, 256 << 20);
    assert_eq!(defaults.max_texture_dimension_2d, 8192);
}

#[test]
fn offscreen_device_and_submission() {
    if env::var_os("FLICK_TEST_GPU").is_none() {
        return;
    }
    let _gpu_lock = test_gpu_lock();
    let mut table = Devices::default();
    let id = table.open(limits(0, 0).expect("limits")).expect("ticket");
    let deadline = Instant::now() + Duration::from_secs(30);
    while !table.ready(id).expect("adapter and device") {
        assert!(Instant::now() < deadline, "opening adapter timed out");
        thread::sleep(Duration::from_millis(2));
    }
    let gpu = table.get(id).expect("ready").clone();
    let mut heap = Heap::new();
    let record = stats::device_info_value(&mut heap, &gpu).expect("device properties");
    assert!(matches!(
        record_field(&heap, &record, "max_buffer_size"),
        Ok(Value::Int(268_435_456))
    ));
    heap.drop_value(record).expect("drop info");
    heap.finish().expect("no leaked references");
    let invalid = gpu.checked(|| {
        gpu.device.create_buffer(&wgpu::BufferDescriptor {
            label: None,
            size: 4,
            usage: wgpu::BufferUsages::empty(),
            mapped_at_creation: false,
        })
    });
    assert_eq!(invalid.expect_err("validation").reason, "Invalid");
    let readback = gpu.device.create_buffer(&wgpu::BufferDescriptor {
        label: None,
        size: 8,
        usage: wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST,
        mapped_at_creation: false,
    });
    gpu.queue.write_buffer(&readback, 0, &[9; 8]);
    let mut encoder = gpu
        .device
        .create_command_encoder(&wgpu::CommandEncoderDescriptor::default());
    encoder.clear_buffer(&readback, 4, Some(4));
    gpu.submit(encoder.finish()).expect("submit");
    let mapped = Arc::new(OnceLock::new());
    let signal = mapped.clone();
    readback.map_async(wgpu::MapMode::Read, .., move |result| {
        signal.set(result).expect("one completion");
    });
    while mapped.get().is_none() {
        assert!(Instant::now() < deadline, "readback timed out");
        gpu.poll().expect("poll");
        thread::sleep(Duration::from_millis(2));
    }
    mapped.get().expect("mapped").as_ref().expect("readable");
    assert_eq!(&*readback.get_mapped_range(..), &[9, 9, 9, 9, 0, 0, 0, 0]);
    readback.unmap();
    let encoder = gpu
        .device
        .create_command_encoder(&wgpu::CommandEncoderDescriptor::default());
    gpu.submit(encoder.finish()).expect("submit before close");
    table.close(id);
    assert_eq!(gpu.poll().expect_err("stale clone").reason, "Closed");
    while !table.retired.is_empty() {
        assert!(Instant::now() < deadline, "queue did not drain");
        table.reap();
        thread::sleep(Duration::from_millis(2));
    }
    assert_eq!(table.live_handle_count(), 0);
}

#[test]
fn host_errors_are_typed_and_leave_no_resources() {
    use super::super::NATIVE_HOST_OPS;
    use HostServiceIntrinsic as H;
    use flick_vm_stdlib::{HostContext, HostServices};

    let mut heap = Heap::new();
    let mut services = HostServices::with_ops(&NATIVE_HOST_OPS);
    let mut fuel = u64::MAX;
    let mut stdout = String::new();
    let bad_config = heap.allocate_record(vec![
        ("max_buffer_size".into(), Value::Int(1)),
        ("max_texture_dimension_2d".into(), Value::Bool(false)),
    ]);
    let wrong = heap.construct(QUEUE, vec![Value::Int64(1)]).expect("queue");
    let stale = heap
        .construct(DEVICE, vec![Value::Int64(-1)])
        .expect("device");
    for (mode, op, arg, reason) in [
        (
            HostMode::Deterministic,
            H::GraphicsOpen,
            Value::Unit,
            "Unavailable",
        ),
        (HostMode::LiveOs, H::GraphicsOpen, bad_config, "Invalid"),
        (HostMode::LiveOs, H::GraphicsInfo, wrong, "Invalid"),
        (HostMode::LiveOs, H::GraphicsQueue, stale, "Closed"),
    ] {
        let mut hooks =
            HostContext::new(&mut fuel, mode, &mut stdout).with_host_services(&mut services);
        let result = run(&mut heap, op, slice::from_ref(&arg), &mut hooks).expect("typed result");
        assert_eq!(heap.tag(&result).expect("tag"), "Prelude.Result.Err");
        let failure = heap.field(&result, 0).expect("error");
        assert_eq!(
            heap.tag(failure).expect("error tag"),
            "Vm.Graphics.Core.GraphicsError.GraphicsError"
        );
        let payload = heap.field(failure, 0).expect("failure");
        let tag = record_field(&heap, payload, "reason").expect("reason");
        assert_eq!(
            heap.tag(tag).expect("reason tag"),
            format!("Vm.Graphics.Core.Reason.{reason}")
        );
        heap.drop_values(vec![arg, result]).expect("release");
        assert_eq!(services.live_handle_count(), 0);
    }
    heap.finish().expect("all heap values released");
}

#[test]
fn failed_open_allows_immediate_retry_before_the_outer_scope_closes() {
    let mut devices = Devices::default();
    for _ in 0..=MAX_DEVICES {
        let (id, worker) = pending(&mut devices, 1);
        worker
            .set(Err(Failure::new("Unavailable", "fault")))
            .expect("fault");
        assert_eq!(
            devices.finish_open(id).expect_err("failed request").reason,
            "Unavailable"
        );
        assert_eq!(devices.live_handle_count(), 0);
        devices.close(id);
    }
}

#[test]
fn gpu_stats_snapshot_is_none_until_host_transitions_occur() {
    let devices = Devices::default();
    assert!(devices.stats_snapshot().is_none());
}
