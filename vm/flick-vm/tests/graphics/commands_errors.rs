//! Recording-host error tests for Flick-side encoder/pass/buffer state
//! machines, cross-device rejection, stale resources / bind-group dependencies,
//! and zero partial submission guarantees on both Reference and Engine tiers.

use std::slice;

use flick_core::ir::Lit;
use flick_core::ir::memory::HostServiceIntrinsic as H;
use flick_vm_core::{Heap, Value};
use flick_vm_stdlib::host::error_format::record_field;
use flick_vm_stdlib::{HostContext, HostMode, eval_host_service};

use super::{TIERS, TRACE, Trace, install, lower};

const STATE_AND_VALIDATION_ERRORS_PROGRAM: &str = r#"module App.Main exposing (main)
import App
import Vm.Graphics as Graphics exposing (GraphicsError(..))

expect_reason :
  String -> Graphics.Reason -> (Unit ->{IO, Async; GraphicsError} Unit)^c ->{IO, Async; AppError}
  Unit
let expect_reason label wanted op =
  let got =
    try
      op ()
      None
    with
    | GraphicsError failure -> Some failure.reason
  if got == Some wanted then
    ()
  else
    App.fail (label ++ ": unexpected GraphicsError reason")

shader_wgsl : String
let shader_wgsl =
  "@vertex fn vs(@location(0) p: vec2<f32>) -> @builtin(position) vec4<f32> { return vec4<f32>(p, 0.0, 1.0); }\n@fragment fn fs() -> @location(0) vec4<f32> { return vec4<f32>(1.0); }"

main : Unit ->{IO, Async; AppError} Unit
let main () =
  try
    // Verify polling a Submission after its device scope closes yields Closed.
    let stale_sub = scope {
      let d0 = Graphics.open_device Graphics.defaults
      let q0 = Graphics.queue d0
      let enc0 = Graphics.create_command_encoder d0
      let cb0 = Graphics.finish enc0
      Graphics.submit q0 [cb0]
    }
    expect_reason "poll closed device submission" Graphics.Closed (fun () ->
      let _ = Graphics.submission_done stale_sub
      ()
    )

    scope {
      let d1 = Graphics.open_device Graphics.defaults
      let d2 = Graphics.open_device Graphics.defaults
      let q1 = Graphics.queue d1
      let q2 = Graphics.queue d2
      let shader = Graphics.create_shader_module d1 { label = "s"; source = shader_wgsl }
      let vbuf = Graphics.create_buffer d1 { size = 64; usage = [Graphics.BufferVertex] }
      let ibuf = Graphics.create_buffer d1 { size = 12; usage = [Graphics.BufferIndex] }
      let tex = Graphics.create_texture d1 (
        Graphics.texture_2d 16 16 Graphics.Rgba8Unorm [Graphics.RenderAttachment]
      )
      let view = Graphics.create_texture_view d1 tex Graphics.default_texture_view
      let pipe = Graphics.create_render_pipeline d1 {
        label = "p"
        layout = None
        vertex = {
          shader = shader
          entry_point = "vs"
          buffers = [
            {
              array_stride = 8
              step_mode = Graphics.StepVertex
              attributes = [{ format = Graphics.Float32x2; offset = 0; shader_location = 0 }]
            },
          ]
        }
        fragment = Some {
          shader = shader
          entry_point = "fs"
          targets = [{ format = Graphics.Rgba8Unorm; blend = Graphics.BlendNone }]
        }
        primitive = Graphics.default_primitive
        depth_stencil = None
      }
      let desc = {
        color_attachments = [
          Graphics.color_attachment
            view
            (Graphics.Clear { r = 0.0; g = 0.0; b = 0.0; a = 1.0 })
            Graphics.Store,
        ]
        depth_stencil = None
      }

      // 1. Double finish.
      let enc_dbl = Graphics.create_command_encoder d1
      let _cb_dbl = Graphics.finish enc_dbl
      expect_reason "double finish" Graphics.Invalid (fun () ->
        let _ = Graphics.finish enc_dbl
        ()
      )
      // begin_render_pass on finished encoder.
      expect_reason "begin pass on finished encoder" Graphics.Invalid (fun () ->
        let _ = Graphics.begin_render_pass enc_dbl desc
        ()
      )

      // 2. Finish with unclosed pass, and nested begin_render_pass.
      let enc_open = Graphics.create_command_encoder d1
      let pass_open = Graphics.begin_render_pass enc_open desc
      expect_reason "nested begin_render_pass" Graphics.Invalid (fun () ->
        let _ = Graphics.begin_render_pass enc_open desc
        ()
      )
      expect_reason "finish with unclosed pass" Graphics.Invalid (fun () ->
        let _ = Graphics.finish enc_open
        ()
      )
      Graphics.end_render_pass pass_open
      // Double end_render_pass and commands on closed pass.
      expect_reason "double end_render_pass" Graphics.Invalid (fun () ->
        Graphics.end_render_pass pass_open
      )
      expect_reason "set_pipeline on closed pass" Graphics.Invalid (fun () ->
        Graphics.set_pipeline pass_open pipe
      )
      expect_reason "set_viewport on closed pass" Graphics.Invalid (fun () ->
        Graphics.set_viewport pass_open {
          x = 0.0
          y = 0.0
          width = 16.0
          height = 16.0
          min_depth = 0.0
          max_depth = 1.0
        }
      )
      expect_reason "set_scissor_rect on closed pass" Graphics.Invalid (fun () ->
        Graphics.set_scissor_rect pass_open { x = 0; y = 0; width = 16; height = 16 }
      )
      expect_reason "set_vertex_buffer on closed pass" Graphics.Invalid (fun () ->
        Graphics.set_vertex_buffer pass_open 0 vbuf Graphics.entire_buffer
      )
      expect_reason "set_index_buffer on closed pass" Graphics.Invalid (fun () ->
        Graphics.set_index_buffer pass_open ibuf Graphics.IndexUint16 Graphics.entire_buffer
      )
      expect_reason "draw on closed pass" Graphics.Invalid (fun () ->
        Graphics.draw pass_open (Graphics.draw_vertices 3)
      )
      expect_reason "draw_indexed on closed pass" Graphics.Invalid (fun () ->
        Graphics.draw_indexed pass_open (Graphics.draw_indices 3)
      )
      let cb_reusable = Graphics.finish enc_open

      // 3. with_render_pass failure leaves pass unclosed so finish refuses.
      let enc_fail = Graphics.create_command_encoder d1
      expect_reason "with_render_pass body fails" Graphics.Invalid (fun () ->
        Graphics.with_render_pass enc_fail desc (fun _ ->
          let _ = Graphics.finish enc_fail
          ()
        )
      )
      expect_reason "finish after failed with_render_pass" Graphics.Invalid (fun () ->
        let _ = Graphics.finish enc_fail
        ()
      )

      // 4. Duplicate CommandBuffer in same batch rejects BEFORE submit and does NOT consume it.
      expect_reason "duplicate cb in same batch" Graphics.Invalid (fun () ->
        let _ = Graphics.submit q1 [cb_reusable, cb_reusable]
        ()
      )

      // 5. Wrong device/queue rejects and does NOT consume cb_reusable.
      expect_reason "wrong queue device" Graphics.Invalid (fun () ->
        let _ = Graphics.submit q2 [cb_reusable]
        ()
      )

      // 6. Batch with valid CB1 + invalid CB2 (missing vertex buffer on draw) submits ZERO partial work
      //    and does NOT consume cb_reusable.
      let enc_bad = Graphics.create_command_encoder d1
      Graphics.with_render_pass enc_bad desc (fun p ->
        Graphics.set_pipeline p pipe
        Graphics.draw p (Graphics.draw_vertices 3)
      )
      let cb_bad = Graphics.finish enc_bad
      expect_reason "batch with invalid second cb" Graphics.Invalid (fun () ->
        let _ = Graphics.submit q1 [cb_reusable, cb_bad]
        ()
      )

      // 7. Because all rejections above left cb_reusable unconsumed, submitting it once now succeeds,
      //    and reusing it a second time fails with Invalid.
      let _sub = Graphics.submit q1 [cb_reusable]
      expect_reason "reuse already-submitted cb" Graphics.Invalid (fun () ->
        let _ = Graphics.submit q1 [cb_reusable]
        ()
      )
      ()
    }
  with
  | GraphicsError failure -> App.fail failure.message
"#;

#[test]
fn state_machine_and_batch_rejections_submit_zero_partial_work() {
    let (program, root) = lower(STATE_AND_VALIDATION_ERRORS_PROGRAM);
    for tier in TIERS {
        let trace = tier.run(&program, &root, None);
        assert_eq!(trace.sim.live_handles(), 0, "{tier:?} leaked handles");
        // Only two submissions should ever be accepted: d0's empty cb0, and d1's final cb_reusable.
        assert_eq!(
            trace.sim.cmds.submissions.len(),
            2,
            "{tier:?} rejected batches must record zero partial submissions"
        );
    }
}

fn unwrap_ok(heap: &mut Heap, val: &Value) -> Value {
    assert_eq!(heap.tag(val).expect("tag"), "Prelude.Result.Ok");
    let rep = heap.field(val, 0).expect("ok payload").representation();
    heap.dup(&rep).expect("dup ok")
}

fn create_view_and_bg(
    heap: &mut Heap,
    dev: &Value,
    hooks: &mut HostContext<'_>,
    roots: &mut Vec<Value>,
) -> (Value, Value, Value) {
    let tex_fmt = heap
        .construct("Vm.Graphics.Core.TextureFormat.Rgba8Unorm", vec![])
        .expect("fmt");
    let tex_use = heap
        .construct("Vm.Graphics.Core.TextureUsage.RenderAttachment", vec![])
        .expect("use");
    let tex_uses = heap.construct("$list", vec![tex_use]).expect("uses");
    let tex_desc = heap.allocate_record(vec![
        ("format".into(), tex_fmt),
        ("height".into(), Value::Int(8)),
        ("mip_level_count".into(), Value::Int(1)),
        ("usage".into(), tex_uses),
        ("width".into(), Value::Int(8)),
    ]);
    let tex_res = eval_host_service(
        heap,
        H::GraphicsTextureCreate,
        &[dev.representation(), tex_desc.representation()],
        hooks,
    )
    .expect("tex");
    let tex = unwrap_ok(heap, &tex_res);
    roots.extend([tex_desc, tex_res]);

    let none = heap.construct("Prelude.Option.None", vec![]).expect("none");
    let view_desc = heap.allocate_record(vec![
        ("base_mip_level".into(), Value::Int(0)),
        ("mip_level_count".into(), none),
    ]);
    let view_res = eval_host_service(
        heap,
        H::GraphicsTextureViewCreate,
        &[
            dev.representation(),
            tex.representation(),
            view_desc.representation(),
        ],
        hooks,
    )
    .expect("view");
    let view = unwrap_ok(heap, &view_res);
    roots.extend([tex, view_desc, view_res]);

    let buf_use = heap
        .construct("Vm.Graphics.Core.BufferUsage.BufferUniform", vec![])
        .expect("ubo use");
    let buf_uses = heap.construct("$list", vec![buf_use]).expect("list");
    let buf_desc = heap.allocate_record(vec![
        ("size".into(), Value::Int(64)),
        ("usage".into(), buf_uses),
    ]);
    let ubo_res = eval_host_service(
        heap,
        H::GraphicsBufferCreate,
        &[dev.representation(), buf_desc.representation()],
        hooks,
    )
    .expect("ubo");
    let ubo = unwrap_ok(heap, &ubo_res);
    roots.extend([buf_desc, ubo_res]);

    let layout = create_ubo_layout(heap, dev, hooks, roots);
    let group = create_ubo_group(heap, dev, &layout, &ubo, hooks, roots);
    roots.push(layout);
    (view, ubo, group)
}

fn create_ubo_layout(
    heap: &mut Heap,
    dev: &Value,
    hooks: &mut HostContext<'_>,
    roots: &mut Vec<Value>,
) -> Value {
    let vis = heap
        .construct("Vm.Graphics.Core.ShaderStage.StageVertex", vec![])
        .expect("vis");
    let bty = heap
        .construct("Vm.Graphics.Core.BindingType.UniformBuffer", vec![])
        .expect("bty");
    let entry = heap.allocate_record(vec![
        ("binding".into(), Value::Int(0)),
        ("binding_type".into(), bty),
        ("visibility".into(), vis),
    ]);
    let entries = heap.construct("$list", vec![entry]).expect("entries");
    let label = heap.literal(&Lit::String("l".into())).expect("lbl");
    let desc = heap.allocate_record(vec![("entries".into(), entries), ("label".into(), label)]);
    let res = eval_host_service(
        heap,
        H::GraphicsBindGroupLayoutCreate,
        &[dev.representation(), desc.representation()],
        hooks,
    )
    .expect("bgl");
    let layout = unwrap_ok(heap, &res);
    roots.extend([desc, res]);
    layout
}

fn create_ubo_group(
    heap: &mut Heap,
    dev: &Value,
    layout: &Value,
    ubo: &Value,
    hooks: &mut HostContext<'_>,
    roots: &mut Vec<Value>,
) -> Value {
    let ubo_dup = heap.dup(ubo).expect("dup ubo");
    let payload = heap.allocate_record(vec![
        ("buffer".into(), ubo_dup),
        ("offset".into(), Value::Int(0)),
        ("size".into(), Value::Int(64)),
    ]);
    let resource = heap
        .construct(
            "Vm.Graphics.Core.BindingResource.BufferResource",
            vec![payload],
        )
        .expect("res");
    let entry = heap.allocate_record(vec![
        ("binding".into(), Value::Int(0)),
        ("resource".into(), resource),
    ]);
    let entries = heap.construct("$list", vec![entry]).expect("entries");
    let label = heap.literal(&Lit::String("bg".into())).expect("lbl");
    let layout_dup = heap.dup(layout).expect("dup layout");
    let desc = heap.allocate_record(vec![
        ("entries".into(), entries),
        ("label".into(), label),
        ("layout".into(), layout_dup),
    ]);
    let res = eval_host_service(
        heap,
        H::GraphicsBindGroupCreate,
        &[dev.representation(), desc.representation()],
        hooks,
    )
    .expect("bg");
    let group = unwrap_ok(heap, &res);
    roots.extend([desc, res]);
    group
}

fn make_load_pass(heap: &mut Heap, view: Value, cmds: Value) -> Value {
    let tgt = heap
        .construct(
            "Vm.Graphics.Commands.RenderTarget.TextureViewTarget",
            vec![view],
        )
        .expect("tgt");
    let load = heap
        .construct("Vm.Graphics.Commands.LoadOp.Load", vec![])
        .expect("load");
    let store = heap
        .construct("Vm.Graphics.Commands.StoreOp.Store", vec![])
        .expect("store");
    let ca = heap.allocate_record(vec![
        ("load_op".into(), load),
        ("store_op".into(), store),
        ("target".into(), tgt),
    ]);
    let cas = heap.construct("$list", vec![ca]).expect("cas");
    let no_depth = heap.construct("Prelude.Option.None", vec![]).expect("none");
    let desc = heap.allocate_record(vec![
        ("color_attachments".into(), cas),
        ("depth_stencil".into(), no_depth),
    ]);
    heap.allocate_record(vec![("commands".into(), cmds), ("descriptor".into(), desc)])
}

#[test]
fn host_rejects_batch_with_destroyed_bind_group_dependency_with_zero_partial_submissions() {
    install();
    TRACE.set(Trace::default());
    let mut heap = Heap::new();
    let mut fuel = u64::MAX;
    let mut stdout = String::new();
    let mut hooks = HostContext::new(&mut fuel, HostMode::LiveOs, &mut stdout);
    let mut roots: Vec<Value> = Vec::new();

    let open_cfg = heap.allocate_record(vec![
        ("max_buffer_size".into(), Value::Int(1024 * 1024)),
        ("max_texture_dimension_2d".into(), Value::Int(256)),
    ]);
    let dev_res = eval_host_service(
        &mut heap,
        H::GraphicsOpen,
        slice::from_ref(&open_cfg),
        &mut hooks,
    )
    .expect("open");
    let dev = unwrap_ok(&mut heap, &dev_res);
    roots.extend([open_cfg, dev_res]);
    let q_res = eval_host_service(
        &mut heap,
        H::GraphicsQueue,
        slice::from_ref(&dev),
        &mut hooks,
    )
    .expect("queue");
    let queue = unwrap_ok(&mut heap, &q_res);
    roots.push(q_res);

    let (view, ubo, group) = create_view_and_bg(&mut heap, &dev, &mut hooks, &mut roots);

    // Destroy UBO while BG is still live.
    eval_host_service(
        &mut heap,
        H::GraphicsBufferDestroy,
        slice::from_ref(&ubo),
        &mut hooks,
    )
    .expect("destroy ubo");

    // Pass 1 valid pass, Pass 2 binds BG referencing destroyed UBO.
    let empty_cmds = heap.construct("$list", vec![]).expect("empty");
    let view_d1 = heap.dup(&view).expect("dup");
    let p1 = make_load_pass(&mut heap, view_d1, empty_cmds);
    let group_dup = heap.dup(&group).expect("dup");
    let set_bg_rec = heap.allocate_record(vec![
        ("bind_group".into(), group_dup),
        ("index".into(), Value::Int(0)),
    ]);
    let set_bg_cmd = heap
        .construct(
            "Vm.Graphics.Commands.RecordedCommand.CmdSetBindGroup",
            vec![set_bg_rec],
        )
        .expect("cmd");
    let p2_cmds = heap.construct("$list", vec![set_bg_cmd]).expect("cmds");
    let view_d2 = heap.dup(&view).expect("dup");
    let p2 = make_load_pass(&mut heap, view_d2, p2_cmds);
    let passes = heap.construct("$list", vec![p1, p2]).expect("passes");
    let dev_dup = heap.dup(&dev).expect("dup");
    let payload = heap.allocate_record(vec![("device".into(), dev_dup), ("passes".into(), passes)]);
    let batch = heap.construct("$list", vec![payload]).expect("batch");

    let submit_res = eval_host_service(
        &mut heap,
        H::GraphicsQueueSubmit,
        &[queue.representation(), batch.representation()],
        &mut hooks,
    )
    .expect("submit");
    assert_eq!(heap.tag(&submit_res).expect("tag"), "Prelude.Result.Err");
    let err_obj = heap.field(&submit_res, 0).expect("err");
    let fail_rec = heap.field(err_obj, 0).expect("failure");
    let reason = record_field(&heap, fail_rec, "reason").expect("reason");
    assert_eq!(
        heap.tag(reason).expect("reason tag"),
        "Vm.Graphics.Core.Reason.Closed"
    );

    eval_host_service(
        &mut heap,
        H::GraphicsClose,
        slice::from_ref(&dev),
        &mut hooks,
    )
    .expect("close");
    let trace = TRACE.take();
    assert!(
        trace.sim.cmds.submissions.is_empty(),
        "stale bind group dependency must submit zero partial work"
    );
    assert_eq!(trace.sim.live_handles(), 0);
    roots.extend([dev, queue, view, ubo, group, batch, submit_res]);
    heap.drop_values(roots).expect("drop");
    heap.finish().expect("no leaks");
}
