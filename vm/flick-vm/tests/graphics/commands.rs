//! Recording-host tests for batched render-pass encoding, exact host-call
//! count, command ordering, submission completion, capability denial, and
//! fiber interruption on both Reference and Engine tiers.

use flick_core::ir::memory::HostServiceIntrinsic as H;
use flick_vm_core::sandbox::{Capability, CapabilitySet, SandboxConfig};
use flick_vm_core::{Error, Heap, ProgramOutcome, Value};
use flick_vm_engine as engine;
use flick_vm_reference as reference;
use flick_vm_stdlib::{HostContext, HostMode, eval_host_service};

use super::{TIERS, TRACE, Tier, Trace, install, lower, main_name};

const BATCHED_DRAWS_PROGRAM: &str = r#"module App.Main exposing (main)
import App
import Vm.Graphics as Graphics exposing (GraphicsError(..))

shader_wgsl : String
let shader_wgsl =
  "@vertex fn vs(@location(0) p: vec2<f32>) -> @builtin(position) vec4<f32> { return vec4<f32>(p, 0.0, 1.0); }\n@fragment fn fs() -> @location(0) vec4<f32> { return vec4<f32>(1.0); }"

record_draws :
  Graphics.RenderPass c -> Int ->{State; GraphicsError} Unit
let rec record_draws pass remaining =
  if remaining <= 0 then
    ()
  else
    Graphics.draw pass (Graphics.draw_vertices 3)
    record_draws pass (remaining - 1)

main : Unit ->{IO, Async; AppError} Unit
let main () =
  try
    scope {
      let d = Graphics.open_device Graphics.defaults
      let q = Graphics.queue d
      match Graphics.latest_submission q with
      | None -> ()
      | Some _ -> App.fail "expected no latest_submission before first submit"

      let shader = Graphics.create_shader_module d { label = "s"; source = shader_wgsl }
      let vbuf = Graphics.create_buffer d { size = 64; usage = [Graphics.BufferVertex] }
      let ibuf = Graphics.create_buffer d { size = 24; usage = [Graphics.BufferIndex] }
      let ubo = Graphics.create_buffer d { size = 64; usage = [Graphics.BufferUniform] }
      let target = Graphics.create_texture d (
        Graphics.texture_2d 32 32 Graphics.Rgba8Unorm [Graphics.RenderAttachment]
      )
      let target_view = Graphics.create_texture_view d target Graphics.default_texture_view
      let depth_tex = Graphics.create_texture d (
        Graphics.texture_2d 32 32 Graphics.Depth24Plus [Graphics.RenderAttachment]
      )
      let depth_view = Graphics.create_texture_view d depth_tex Graphics.default_texture_view
      let bgl = Graphics.create_bind_group_layout d {
        label = "bgl"
        entries = [
          { binding = 0; visibility = Graphics.StageVertex; binding_type = Graphics.UniformBuffer },
        ]
      }
      let pl = Graphics.create_pipeline_layout d { label = "pl"; bind_group_layouts = [bgl] }
      let bg = Graphics.create_bind_group d {
        label = "bg"
        layout = bgl
        entries = [
          { binding = 0; resource = Graphics.BufferResource { buffer = ubo; offset = 0; size = 64 } },
        ]
      }
      let pipe = Graphics.create_render_pipeline d {
        label = "p"
        layout = Some pl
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
        depth_stencil = Some {
          format = Graphics.Depth24Plus
          depth_write_enabled = true
          depth_compare = Graphics.CompareLess
        }
      }
      let pass_desc = {
        color_attachments = [
          Graphics.color_attachment
            target_view
            (Graphics.Clear { r = 0.0; g = 0.0; b = 0.0; a = 1.0 })
            Graphics.Store,
        ]
        depth_stencil =
          Some (Graphics.depth_attachment depth_view (Graphics.Clear 1.0) Graphics.Store)
      }

      // Command buffer 1: two passes (25 draws + 24 draws = 49 draws).
      let enc1 = Graphics.create_command_encoder d
      Graphics.with_render_pass enc1 pass_desc (fun p ->
        Graphics.set_viewport p {
          x = 0.0
          y = 0.0
          width = 32.0
          height = 32.0
          min_depth = 0.0
          max_depth = 1.0
        }
        Graphics.set_scissor_rect p { x = 0; y = 0; width = 32; height = 32 }
        Graphics.set_pipeline p pipe
        Graphics.set_bind_group p 0 bg
        Graphics.set_vertex_buffer p 0 vbuf Graphics.entire_buffer
        record_draws p 25
      )
      let p2 = Graphics.begin_render_pass enc1 pass_desc
      Graphics.set_pipeline p2 pipe
      Graphics.set_vertex_buffer p2 0 vbuf Graphics.entire_buffer
      record_draws p2 24
      Graphics.end_render_pass p2
      let cb1 = Graphics.finish enc1

      // Command buffer 2: one pass with indexed draw (50th draw in the batch).
      let enc2 = Graphics.create_command_encoder d
      Graphics.with_render_pass enc2 pass_desc (fun p ->
        Graphics.set_pipeline p pipe
        Graphics.set_vertex_buffer p 0 vbuf Graphics.entire_buffer
        Graphics.set_index_buffer p ibuf Graphics.IndexUint16 Graphics.entire_buffer
        Graphics.draw_indexed p (Graphics.draw_indices_instanced 6 2)
      )
      let cb2 = Graphics.finish enc2

      let sub = Graphics.submit q [cb1, cb2]
      if not (Graphics.submission_done sub) then
        App.fail "expected submission_done true"
      Graphics.await_submission sub
      match Graphics.latest_submission q with
      | None -> App.fail "expected Some from latest_submission after submit"
      | Some latest -> Graphics.await_submission latest
      Graphics.on_submitted_work_done q
      ()
    }
  with
  | GraphicsError failure -> App.fail failure.message
"#;

#[test]
fn fifty_draws_across_three_passes_submit_in_one_host_call_and_preserve_order() {
    let (program, root) = lower(BATCHED_DRAWS_PROGRAM);
    for tier in TIERS {
        let trace = tier.run(&program, &root, None);
        assert_eq!(trace.sim.live_handles(), 0, "{tier:?} leaked handles");
        let submits = trace
            .ops
            .iter()
            .filter(|&&op| op == H::GraphicsQueueSubmit)
            .count();
        assert_eq!(
            submits, 1,
            "{tier:?} must submit batch in exactly 1 host call"
        );
        assert_eq!(trace.sim.cmds.submissions.len(), 1);
        let log = &trace.sim.cmds.submissions[0];
        assert_eq!(log.seq, 1);
        assert_eq!(log.passes.len(), 3);
        // Pass 1: 5 state commands + 25 draws = 30 commands in exact order.
        assert_eq!(log.passes[0].commands.len(), 30);
        assert_eq!(log.passes[0].commands[0], "set_viewport");
        assert_eq!(log.passes[0].commands[1], "set_scissor_rect(0,0,32,32)");
        assert!(log.passes[0].commands[2].starts_with("set_pipeline("));
        assert!(log.passes[0].commands[3].starts_with("set_bind_group(0,"));
        assert!(log.passes[0].commands[4].starts_with("set_vertex_buffer(0,"));
        assert!(
            log.passes[0].commands[5..]
                .iter()
                .all(|c| c == "draw(3,1,0,0)")
        );
        // Pass 2: 2 state commands + 24 draws = 26 commands.
        assert_eq!(log.passes[1].commands.len(), 26);
        assert!(
            log.passes[1].commands[2..]
                .iter()
                .all(|c| c == "draw(3,1,0,0)")
        );
        // Pass 3: 3 state commands + 1 draw_indexed.
        assert_eq!(log.passes[2].commands.len(), 4);
        assert_eq!(log.passes[2].commands[3], "draw_indexed(6,2,0,0,0)");
    }
}

#[test]
fn interrupting_await_submission_leaves_zero_leaks_and_closes_device() {
    let (program, root) = lower(
        r"module App.Main exposing (main)
import App
import Effect
import Fiber
import Vm.Graphics as Graphics exposing (GraphicsError(..))

main : Unit ->{IO, Async; AppError} Unit
let main () = scope s {
  let waiter = Fiber.spawn s (fun _ -> ()) (task {
    try
      scope {
        let d = Graphics.open_device Graphics.defaults
        let q = Graphics.queue d
        let enc = Graphics.create_command_encoder d
        let cb = Graphics.finish enc
        let sub = Graphics.submit q [cb]
        Graphics.await_submission sub
      }
    with
    | GraphicsError failure -> App.fail failure.message
  })
  Effect.yield_now ()
  Effect.yield_now ()
  Effect.yield_now ()
  Effect.yield_now ()
  Fiber.interrupt waiter
}
",
    );
    for tier in TIERS {
        let trace = tier.run_with(
            &program,
            &root,
            Trace {
                pending: Some(H::GraphicsSubmissionPoll),
                ..Trace::default()
            },
        );
        assert_eq!(trace.sim.live_handles(), 0, "{tier:?} leaked handles");
        assert!(
            trace.ops.contains(&H::GraphicsQueueSubmit),
            "{tier:?} expected submit"
        );
        assert!(
            trace.ops.contains(&H::GraphicsSubmissionPoll),
            "{tier:?} expected poll"
        );
        assert_eq!(
            trace.ops.last().copied(),
            Some(H::GraphicsClose),
            "{tier:?} expected GraphicsClose on interrupt"
        );
    }
}

#[test]
fn command_submission_ops_enforce_graphics_capability() {
    install();
    let (program, _) = lower(BATCHED_DRAWS_PROGRAM);
    let grants = CapabilitySet::all().deny(Capability::Graphics);
    let sandbox = SandboxConfig {
        capabilities: grants,
        ..SandboxConfig::untrusted()
    };
    let mut heap = Heap::new();
    for tier in TIERS {
        let entry = main_name();
        let report = match tier {
            Tier::Reference => reference::execute_sandboxed_main_program_outcome(
                &mut heap,
                &program,
                &entry,
                HostMode::LiveOs,
                &sandbox,
            ),
            Tier::Engine => engine::execute_sandboxed_main_program_outcome(
                &mut heap,
                &program,
                &entry,
                HostMode::LiveOs,
                &sandbox,
            )
            .expect("prepare"),
        };
        assert!(
            matches!(
                report.outcome,
                ProgramOutcome::Fault(Error::CapabilityDenied {
                    capability: Capability::Graphics,
                    ..
                })
            ),
            "{tier:?} {report:?}"
        );
    }
    let mut fuel = u64::MAX;
    let mut stdout = String::new();
    let mut hooks =
        HostContext::new(&mut fuel, HostMode::LiveOs, &mut stdout).with_capabilities(grants);
    for op in [
        H::GraphicsQueueSubmit,
        H::GraphicsSubmissionPoll,
        H::GraphicsQueueLastSubmission,
    ] {
        let args: Vec<Value> = (0..op.arity()).map(|_| Value::Unit).collect();
        assert!(
            matches!(
                eval_host_service(&mut heap, op, &args, &mut hooks),
                Err(Error::CapabilityDenied {
                    capability: Capability::Graphics,
                    ..
                })
            ),
            "{op:?} must require Capability::Graphics"
        );
    }
    assert!(TRACE.take().ops.is_empty());
    heap.finish().expect("no leaks");
}
