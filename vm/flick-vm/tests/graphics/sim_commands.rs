//! Deterministic in-memory render-pass command validation, submission sequence
//! tracking, and recording log for `SimGpu`.

#[path = "sim_commands_validate.rs"]
mod validate;

use std::collections::{BTreeMap, BTreeSet};

use flick_core::ir::memory::HostServiceIntrinsic as H;
use flick_vm_core::{Error, Heap, Value};
use flick_vm_stdlib::host::error_format::record_field;
use flick_vm_stdlib::host::graphics_error;

use super::{SimGpu, handle1, handle2, int_field, list_items, non_neg, ok};

const TEX_RENDER: u32 = 1 << 3;
const MAX_CBS: usize = 64;
const MAX_PASSES: usize = 256;
const MAX_CMDS: usize = 16_384;

#[derive(Debug)]
pub(super) struct SimBg {
    pub(super) device: i64,
    pub(super) bufs: Vec<i64>,
    pub(super) views: Vec<i64>,
    pub(super) samplers: Vec<i64>,
}

#[derive(Debug, Clone, Copy)]
pub(super) struct SimPipe {
    pub(super) device: i64,
    pub(super) vbufs: usize,
    pub(super) strip: bool,
    pub(super) color_count: usize,
    pub(super) has_depth: bool,
}

#[derive(Debug, Clone)]
pub(crate) struct SimPassLog {
    pub(crate) targets_frame: bool,
    pub(crate) commands: Vec<String>,
}

#[derive(Debug, Clone)]
pub(crate) struct SimSubmitLog {
    pub(crate) seq: i64,
    pub(crate) live_handles: usize,
    pub(crate) outstanding_before: i64,
    pub(crate) passes: Vec<SimPassLog>,
}

#[derive(Debug)]
pub(crate) struct SimCommands {
    next_seq: BTreeMap<i64, i64>,
    last_ok_seq: BTreeMap<i64, i64>,
    completed_seq: BTreeMap<i64, i64>,
    pub(crate) window_device: Option<i64>,
    pub(crate) window_size: (usize, usize),
    pub(crate) surface_format: &'static str,
    pub(crate) active_frame: Option<i64>,
    next_frame_id: i64,
    pub(crate) frame_passes: usize,
    pub(crate) submissions: Vec<SimSubmitLog>,
    pub(crate) write_buffer_sizes: Vec<usize>,
}

impl Default for SimCommands {
    fn default() -> Self {
        Self {
            next_seq: BTreeMap::new(),
            last_ok_seq: BTreeMap::new(),
            completed_seq: BTreeMap::new(),
            window_device: None,
            window_size: (800, 500),
            surface_format: "Bgra8UnormSrgb",
            active_frame: None,
            next_frame_id: 3,
            frame_passes: 0,
            submissions: Vec::new(),
            write_buffer_sizes: Vec::new(),
        }
    }
}

impl SimCommands {
    pub(crate) fn outstanding_total(&self) -> i64 {
        self.last_ok_seq
            .iter()
            .map(|(d, &last)| last - self.completed_seq.get(d).copied().unwrap_or(0))
            .sum()
    }
    pub(super) fn close_device(&mut self, device: i64) {
        self.next_seq.remove(&device);
        self.last_ok_seq.remove(&device);
        self.completed_seq.remove(&device);
        if self.window_device == Some(device) {
            self.window_device = None;
            self.active_frame = None;
        }
    }

    pub(crate) fn on_window_open(&mut self, heap: &Heap, dev_val: &Value) -> Result<(), Error> {
        let d = handle1(heap, dev_val, "$vm_gpu_device")?;
        self.window_device = Some(d);
        self.window_size = (800, 500);
        self.active_frame = None;
        Ok(())
    }

    pub(crate) fn on_window_close(&mut self) {
        self.window_device = None;
        self.active_frame = None;
    }

    pub(crate) fn on_frame_acquire(&mut self) -> i64 {
        let id = self.next_frame_id;
        self.next_frame_id += 1;
        self.active_frame = Some(id);
        id
    }

    pub(crate) fn on_frame_end(&mut self) {
        self.active_frame = None;
    }

    pub(crate) fn set_window_size(&mut self, width: usize, height: usize) {
        self.window_size = (width, height);
    }

    pub(crate) fn try_run_window_op(
        &mut self,
        heap: &mut Heap,
        op: H,
        args: &[Value],
        finishes: &mut Vec<String>,
    ) -> Option<Result<Value, Error>> {
        let res = match op {
            H::WindowOpen => self
                .on_window_open(heap, &args[0])
                .and_then(|()| heap.construct("$vm_window", vec![Value::Int64(2)]))
                .and_then(|v| ok(heap, v)),
            H::WindowSurfaceFormat => heap
                .construct(
                    &format!("Vm.Graphics.Core.TextureFormat.{}", self.surface_format),
                    vec![],
                )
                .and_then(|v| ok(heap, v)),
            H::WindowAcquire => {
                let fid = self.on_frame_acquire();
                heap.construct("$vm_frame", vec![Value::Int64(fid)])
                    .and_then(|v| ok(heap, v))
            }
            H::WindowFinish => {
                self.on_frame_end();
                let tag = heap.tag(&args[1]).map(str::to_owned);
                tag.and_then(|t| {
                    finishes.push(t);
                    ok(heap, Value::Unit)
                })
            }
            H::WindowAbandon => {
                self.on_frame_end();
                Ok(Value::Unit)
            }
            H::WindowClose => {
                self.on_window_close();
                Ok(Value::Unit)
            }
            _ => return None,
        };
        Some(res)
    }
}

fn float_field(heap: &Heap, rec: &Value, name: &str) -> Result<f64, Error> {
    match record_field(heap, rec, name)? {
        Value::Float(f) => Ok(*f),
        Value::Int(n) => Ok(f64::from(*n)),
        _ => Err(Error::ExpectedFloat),
    }
}

fn check_slice(
    heap: &Heap,
    val: &Value,
    buf_len: usize,
    align: usize,
) -> Result<Result<usize, &'static str>, Error> {
    let Some(off) = non_neg(int_field(heap, val, "offset")?) else {
        return Ok(Err("negative slice offset"));
    };
    if !off.is_multiple_of(align) || off > buf_len {
        return Ok(Err("invalid slice offset"));
    }
    let sz_opt = record_field(heap, val, "size")?;
    let len = if heap.tag(sz_opt)? == "Prelude.Option.Some" {
        let Value::Int(raw) = heap.field(sz_opt, 0)? else {
            return Ok(Err("invalid slice size"));
        };
        let Some(sz) = non_neg(*raw) else {
            return Ok(Err("negative slice size"));
        };
        if !sz.is_multiple_of(align) || off.checked_add(sz).is_none_or(|e| e > buf_len) {
            return Ok(Err("slice out of bounds"));
        }
        sz
    } else {
        buf_len - off
    };
    Ok(Ok(len))
}

type CheckRes<T> = Result<Result<T, (&'static str, &'static str)>, Error>;

struct PassCheck {
    width: usize,
    height: usize,
    color_count: usize,
    has_depth: bool,
    targets_frame: bool,
    att_views: BTreeSet<i64>,
    pipe: Option<SimPipe>,
    vb_slots: BTreeSet<usize>,
    index: Option<(usize, usize)>,
}

impl SimGpu {
    pub(super) fn try_run_command_op(
        &mut self,
        heap: &mut Heap,
        op: H,
        args: &[Value],
        pending: bool,
    ) -> Option<Result<Value, Error>> {
        let res = match op {
            H::GraphicsQueueSubmit => self.queue_submit(heap, &args[0], &args[1]),
            H::GraphicsSubmissionPoll => self.submission_poll(heap, &args[0], pending),
            H::GraphicsQueueLastSubmission => self.queue_last_submission(heap, &args[0]),
            _ => return None,
        };
        Some(res)
    }

    fn check_view(
        &self,
        heap: &Heap,
        d: i64,
        view_val: &Value,
        expect_color: bool,
        dims: &mut Option<(usize, usize)>,
        att_views: &mut BTreeSet<i64>,
    ) -> CheckRes<()> {
        let (vo, vid) = handle2(heap, view_val, "$vm_gpu_texture_view")?;
        if vo != d {
            return Ok(Err(("Invalid", "wrong device attachment view")));
        }
        let Some(&(_, tid)) = self.views.get(&vid) else {
            return Ok(Err(("Closed", "destroyed attachment view")));
        };
        let Some(tex) = self.textures.get(&tid) else {
            return Ok(Err(("Closed", "destroyed attachment texture")));
        };
        if !att_views.insert(vid) || (tex.usage & TEX_RENDER) == 0 || tex.copyable != expect_color {
            return Ok(Err(("Invalid", "invalid render attachment")));
        }
        if let Some((w, h)) = *dims {
            if w != tex.width || h != tex.height {
                return Ok(Err(("Invalid", "mismatched attachment dimensions")));
            }
        } else {
            *dims = Some((tex.width, tex.height));
        }
        Ok(Ok(()))
    }

    fn validate_pass_desc(&self, heap: &Heap, d: i64, desc: &Value) -> CheckRes<PassCheck> {
        let colors = list_items(heap, record_field(heap, desc, "color_attachments")?)?;
        let depth_opt = record_field(heap, desc, "depth_stencil")?;
        let has_depth = heap.tag(depth_opt)? == "Prelude.Option.Some";
        if colors.is_empty() && !has_depth {
            return Ok(Err(("Invalid", "render pass has no attachments")));
        }
        let mut dims = None;
        let mut att_views = BTreeSet::new();
        let mut seen_frame = false;
        for ca in colors {
            let target = record_field(heap, ca, "target")?;
            match heap.tag(target)? {
                "Vm.Graphics.Commands.RenderTarget.TextureViewTarget" => {
                    if let Err(e) = self.check_view(
                        heap,
                        d,
                        heap.field(target, 0)?,
                        true,
                        &mut dims,
                        &mut att_views,
                    )? {
                        return Ok(Err(e));
                    }
                }
                "Vm.Graphics.Commands.RenderTarget.FrameTarget" => {
                    let fid = handle1(heap, heap.field(target, 0)?, "$vm_frame")?;
                    if self.cmds.active_frame != Some(fid) {
                        return Ok(Err(("Closed", "stale or foreign window frame")));
                    }
                    if self.cmds.window_device != Some(d) {
                        return Ok(Err(("Invalid", "window frame belongs to different device")));
                    }
                    if seen_frame {
                        return Ok(Err(("Invalid", "duplicate window frame target in pass")));
                    }
                    let (fw, fh) = self.cmds.window_size;
                    if fw == 0 || fh == 0 {
                        return Ok(Err(("Invalid", "window surface is minimized")));
                    }
                    if let Some((w, h)) = dims {
                        if w != fw || h != fh {
                            return Ok(Err(("Invalid", "mismatched attachment dimensions")));
                        }
                    } else {
                        dims = Some((fw, fh));
                    }
                    seen_frame = true;
                }
                _ => return Ok(Err(("Unsupported", "unknown render target"))),
            }
            let load = record_field(heap, ca, "load_op")?;
            if heap.tag(load)? == "Vm.Graphics.Commands.LoadOp.Clear" {
                let c = heap.field(load, 0)?;
                for f in ["r", "g", "b", "a"] {
                    if !float_field(heap, c, f)?.is_finite() {
                        return Ok(Err(("Invalid", "non-finite clear color")));
                    }
                }
            }
        }
        if has_depth {
            let ds = heap.field(depth_opt, 0)?;
            if let Err(e) = self.check_view(
                heap,
                d,
                record_field(heap, ds, "target")?,
                false,
                &mut dims,
                &mut att_views,
            )? {
                return Ok(Err(e));
            }
            let dload = record_field(heap, ds, "depth_load_op")?;
            if heap.tag(dload)? == "Vm.Graphics.Commands.LoadOp.Clear" {
                let Value::Float(v) = heap.field(dload, 0)? else {
                    return Ok(Err(("Invalid", "invalid depth clear")));
                };
                if !v.is_finite() || !(0.0..=1.0).contains(v) {
                    return Ok(Err(("Invalid", "depth clear out of range")));
                }
            }
        }
        let (width, height) = dims.expect("non-empty attachments");
        Ok(Ok(PassCheck {
            width,
            height,
            color_count: colors.len(),
            has_depth,
            targets_frame: seen_frame,
            att_views,
            pipe: None,
            vb_slots: BTreeSet::new(),
            index: None,
        }))
    }

    fn queue_submit(
        &mut self,
        heap: &mut Heap,
        queue: &Value,
        list: &Value,
    ) -> Result<Value, Error> {
        let d = handle1(heap, queue, "$vm_gpu_queue")?;
        if !self.devices.contains_key(&d) {
            return graphics_error(heap, "Closed", "closed device");
        }
        let cbs = list_items(heap, list)?;
        if cbs.len() > MAX_CBS {
            return graphics_error(heap, "Invalid", "too many command buffers in batch");
        }
        let (mut total_passes, mut total_cmds) = (0_usize, 0_usize);
        let mut logged_passes = Vec::new();
        for cb in cbs {
            if handle1(heap, record_field(heap, cb, "device")?, "$vm_gpu_device")? != d {
                return graphics_error(
                    heap,
                    "Invalid",
                    "command buffer belongs to different device",
                );
            }
            let passes = list_items(heap, record_field(heap, cb, "passes")?)?;
            total_passes += passes.len();
            if total_passes > MAX_PASSES {
                return graphics_error(heap, "Invalid", "too many render passes in batch");
            }
            for pass in passes {
                let mut st = match self.validate_pass_desc(
                    heap,
                    d,
                    record_field(heap, pass, "descriptor")?,
                )? {
                    Ok(st) => st,
                    Err((r, m)) => return graphics_error(heap, r, m),
                };
                let cmds = list_items(heap, record_field(heap, pass, "commands")?)?;
                total_cmds += cmds.len();
                if total_cmds > MAX_CMDS {
                    return graphics_error(heap, "Invalid", "too many commands in batch");
                }
                let mut cmd_log = Vec::with_capacity(cmds.len());
                for cmd in cmds {
                    match self.validate_cmd(heap, d, cmd, &mut st)? {
                        Ok(label) => cmd_log.push(label),
                        Err((r, m)) => return graphics_error(heap, r, m),
                    }
                }
                logged_passes.push(SimPassLog {
                    targets_frame: st.targets_frame,
                    commands: cmd_log,
                });
            }
        }
        let frame_pass_delta = logged_passes.iter().filter(|p| p.targets_frame).count();
        self.cmds.frame_passes += frame_pass_delta;
        let live_handles = self.live_handles();
        let completed = self.cmds.completed_seq.get(&d).copied().unwrap_or(0);
        let prev_last = self.cmds.last_ok_seq.get(&d).copied().unwrap_or(0);
        let outstanding_before = prev_last - completed;
        let entry = self.cmds.next_seq.entry(d).or_insert(1);
        let seq = *entry;
        *entry += 1;
        self.cmds.last_ok_seq.insert(d, seq);
        self.cmds.submissions.push(SimSubmitLog {
            seq,
            live_handles,
            outstanding_before,
            passes: logged_passes,
        });
        let h = heap.construct(
            "$vm_gpu_submission",
            vec![Value::Int64(d), Value::Int64(seq)],
        )?;
        ok(heap, h)
    }

    fn submission_poll(
        &mut self,
        heap: &mut Heap,
        sub: &Value,
        pending: bool,
    ) -> Result<Value, Error> {
        let (d, seq) = handle2(heap, sub, "$vm_gpu_submission")?;
        if !self.devices.contains_key(&d) {
            return graphics_error(heap, "Closed", "closed device");
        }
        let last = self.cmds.last_ok_seq.get(&d).copied().unwrap_or(0);
        if seq <= 0 || seq > last {
            return graphics_error(heap, "Invalid", "unknown submission handle");
        }
        if pending {
            return ok(heap, Value::Bool(false));
        }
        let done = self.cmds.completed_seq.entry(d).or_insert(0);
        if seq > *done {
            *done = seq;
        }
        ok(heap, Value::Bool(true))
    }

    fn queue_last_submission(&self, heap: &mut Heap, queue: &Value) -> Result<Value, Error> {
        let d = handle1(heap, queue, "$vm_gpu_queue")?;
        if !self.devices.contains_key(&d) {
            return graphics_error(heap, "Closed", "closed device");
        }
        let val = if let Some(&seq) = self.cmds.last_ok_seq.get(&d) {
            let sub = heap.construct(
                "$vm_gpu_submission",
                vec![Value::Int64(d), Value::Int64(seq)],
            )?;
            heap.construct("Prelude.Option.Some", vec![sub])?
        } else {
            heap.construct("Prelude.Option.None", vec![])?
        };
        ok(heap, val)
    }
}
