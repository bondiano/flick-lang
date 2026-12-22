//! Per-command validation helpers for `SimGpu`'s deterministic render-pass
//! command recording host.

use flick_vm_core::{Heap, Value};
use flick_vm_stdlib::host::error_format::record_field;

use super::super::{BUF_INDEX, BUF_VERTEX, SimGpu, handle2, int_field, non_neg};
use super::{CheckRes, PassCheck, check_slice, float_field};

impl SimGpu {
    fn validate_raster_cmd(
        heap: &Heap,
        name: &str,
        payload: &Value,
        st: &PassCheck,
    ) -> CheckRes<String> {
        let inv = |msg| Ok(Err(("Invalid", msg)));
        match name {
            "CmdSetViewport" => {
                let left = float_field(heap, payload, "x")?;
                let top = float_field(heap, payload, "y")?;
                let width = float_field(heap, payload, "width")?;
                let height = float_field(heap, payload, "height")?;
                let lo = float_field(heap, payload, "min_depth")?;
                let hi = float_field(heap, payload, "max_depth")?;
                let max_w = u32::try_from(st.width).map_or(f64::INFINITY, f64::from);
                let max_h = u32::try_from(st.height).map_or(f64::INFINITY, f64::from);
                if ![left, top, width, height, lo, hi]
                    .iter()
                    .all(|v| v.is_finite())
                    || left < 0.0
                    || top < 0.0
                    || width <= 0.0
                    || height <= 0.0
                    || left + width > max_w
                    || top + height > max_h
                    || lo < 0.0
                    || hi > 1.0
                    || lo > hi
                {
                    return inv("invalid viewport");
                }
                Ok(Ok("set_viewport".into()))
            }
            "CmdSetScissorRect" => {
                let (Some(left), Some(top), Some(width), Some(height)) = (
                    non_neg(int_field(heap, payload, "x")?),
                    non_neg(int_field(heap, payload, "y")?),
                    non_neg(int_field(heap, payload, "width")?),
                    non_neg(int_field(heap, payload, "height")?),
                ) else {
                    return inv("negative scissor");
                };
                if left.checked_add(width).is_none_or(|e| e > st.width)
                    || top.checked_add(height).is_none_or(|e| e > st.height)
                {
                    return inv("scissor out of bounds");
                }
                Ok(Ok(format!(
                    "set_scissor_rect({left},{top},{width},{height})"
                )))
            }
            _ => Ok(Err(("Unsupported", "unknown raster command"))),
        }
    }

    fn validate_bind_cmd(
        &self,
        heap: &Heap,
        dev_id: i64,
        name: &str,
        payload: &Value,
        st: &mut PassCheck,
    ) -> CheckRes<String> {
        let inv = |msg| Ok(Err(("Invalid", msg)));
        let cls = |msg| Ok(Err(("Closed", msg)));
        match name {
            "CmdSetPipeline" => {
                let (po, pid) = handle2(heap, payload, "$vm_gpu_render_pipeline")?;
                if po != dev_id {
                    return inv("wrong device pipeline");
                }
                let Some(&pipe) = self.pipe.pipelines.get(&pid) else {
                    return cls("destroyed pipeline");
                };
                if pipe.color_count != st.color_count || pipe.has_depth != st.has_depth {
                    return inv("pipeline attachment mismatch");
                }
                st.pipe = Some(pipe);
                Ok(Ok(format!("set_pipeline({pid})")))
            }
            "CmdSetBindGroup" => {
                let Some(idx) = non_neg(int_field(heap, payload, "index")?).filter(|&i| i < 4)
                else {
                    return inv("invalid bind group index");
                };
                let (bo, bg_id) = handle2(
                    heap,
                    record_field(heap, payload, "bind_group")?,
                    "$vm_gpu_bind_group",
                )?;
                if bo != dev_id {
                    return inv("wrong device bind group");
                }
                let Some(bg) = self.pipe.bind_groups.get(&bg_id) else {
                    return cls("destroyed bind group");
                };
                if bg.bufs.iter().any(|b| !self.buffers.contains_key(b))
                    || bg.views.iter().any(|v| !self.views.contains_key(v))
                    || bg.samplers.iter().any(|s| !self.samplers.contains_key(s))
                {
                    return cls("bind group dependency destroyed");
                }
                if bg.views.iter().any(|v| st.att_views.contains(v)) {
                    return inv("view bound as both attachment and sampled");
                }
                Ok(Ok(format!("set_bind_group({idx},{bg_id})")))
            }
            _ => Ok(Err(("Unsupported", "unknown bind command"))),
        }
    }

    fn validate_buffer_cmd(
        &self,
        heap: &Heap,
        dev_id: i64,
        name: &str,
        payload: &Value,
        st: &mut PassCheck,
    ) -> CheckRes<String> {
        let inv = |msg| Ok(Err(("Invalid", msg)));
        let cls = |msg| Ok(Err(("Closed", msg)));
        match name {
            "CmdSetVertexBuffer" => {
                let Some(slot) = non_neg(int_field(heap, payload, "slot")?).filter(|&s| s < 8)
                else {
                    return inv("invalid vertex slot");
                };
                let (bo, bid) = handle2(
                    heap,
                    record_field(heap, payload, "buffer")?,
                    "$vm_gpu_buffer",
                )?;
                if bo != dev_id {
                    return inv("wrong device vertex buffer");
                }
                let Some(buf) = self.buffers.get(&bid) else {
                    return cls("destroyed vertex buffer");
                };
                if (buf.usage & BUF_VERTEX) == 0 {
                    return inv("buffer lacks BufferVertex");
                }
                if let Err(msg) = check_slice(
                    heap,
                    record_field(heap, payload, "slice")?,
                    buf.data.len(),
                    4,
                )? {
                    return inv(msg);
                }
                st.vb_slots.insert(slot);
                Ok(Ok(format!("set_vertex_buffer({slot},{bid})")))
            }
            "CmdSetIndexBuffer" => {
                let (bo, bid) = handle2(
                    heap,
                    record_field(heap, payload, "buffer")?,
                    "$vm_gpu_buffer",
                )?;
                if bo != dev_id {
                    return inv("wrong device index buffer");
                }
                let Some(buf) = self.buffers.get(&bid) else {
                    return cls("destroyed index buffer");
                };
                if (buf.usage & BUF_INDEX) == 0 {
                    return inv("buffer lacks BufferIndex");
                }
                let elem = match heap.tag(record_field(heap, payload, "format")?)? {
                    "Vm.Graphics.Commands.IndexFormat.IndexUint16" => 2,
                    "Vm.Graphics.Commands.IndexFormat.IndexUint32" => 4,
                    _ => return Ok(Err(("Unsupported", "unknown index format"))),
                };
                let len = match check_slice(
                    heap,
                    record_field(heap, payload, "slice")?,
                    buf.data.len(),
                    elem,
                )? {
                    Ok(size) => size,
                    Err(msg) => return inv(msg),
                };
                st.index = Some((elem, len));
                Ok(Ok(format!("set_index_buffer({bid},{elem})")))
            }
            _ => Ok(Err(("Unsupported", "unknown buffer command"))),
        }
    }

    fn validate_draw_cmd(
        heap: &Heap,
        name: &str,
        payload: &Value,
        st: &PassCheck,
    ) -> CheckRes<String> {
        let inv = |msg| Ok(Err(("Invalid", msg)));
        match name {
            "CmdDraw" => {
                let Some(pipe) = st.pipe else {
                    return inv("draw before set_pipeline");
                };
                if (0..pipe.vbufs).any(|s| !st.vb_slots.contains(&s)) {
                    return inv("missing vertex buffer slot");
                }
                let (Some(vc), Some(ic), Some(fv), Some(fi)) = (
                    non_neg(int_field(heap, payload, "vertex_count")?),
                    non_neg(int_field(heap, payload, "instance_count")?),
                    non_neg(int_field(heap, payload, "first_vertex")?),
                    non_neg(int_field(heap, payload, "first_instance")?),
                ) else {
                    return inv("negative draw arg");
                };
                Ok(Ok(format!("draw({vc},{ic},{fv},{fi})")))
            }
            "CmdDrawIndexed" => {
                let Some(pipe) = st.pipe else {
                    return inv("draw_indexed before set_pipeline");
                };
                if pipe.strip || (0..pipe.vbufs).any(|s| !st.vb_slots.contains(&s)) {
                    return inv("invalid draw_indexed pipeline state");
                }
                let Some((elem, byte_len)) = st.index else {
                    return inv("draw_indexed before set_index_buffer");
                };
                let (Some(ic), Some(inst), Some(fi), Some(finst)) = (
                    non_neg(int_field(heap, payload, "index_count")?),
                    non_neg(int_field(heap, payload, "instance_count")?),
                    non_neg(int_field(heap, payload, "first_index")?),
                    non_neg(int_field(heap, payload, "first_instance")?),
                ) else {
                    return inv("negative draw_indexed arg");
                };
                let bv = int_field(heap, payload, "base_vertex")?;
                if fi.checked_add(ic).is_none_or(|e| e > byte_len / elem) {
                    return inv("index range out of bounds");
                }
                Ok(Ok(format!("draw_indexed({ic},{inst},{fi},{bv},{finst})")))
            }
            _ => Ok(Err(("Unsupported", "unknown draw command"))),
        }
    }

    pub(super) fn validate_cmd(
        &self,
        heap: &Heap,
        dev_id: i64,
        cmd: &Value,
        st: &mut PassCheck,
    ) -> CheckRes<String> {
        let Some(name) = heap
            .tag(cmd)?
            .strip_prefix("Vm.Graphics.Commands.RecordedCommand.")
        else {
            return Ok(Err(("Unsupported", "unknown recorded command")));
        };
        let payload = heap.field(cmd, 0)?;
        match name {
            "CmdSetViewport" | "CmdSetScissorRect" => {
                Self::validate_raster_cmd(heap, name, payload, st)
            }
            "CmdSetPipeline" | "CmdSetBindGroup" => {
                self.validate_bind_cmd(heap, dev_id, name, payload, st)
            }
            "CmdSetVertexBuffer" | "CmdSetIndexBuffer" => {
                self.validate_buffer_cmd(heap, dev_id, name, payload, st)
            }
            "CmdDraw" | "CmdDrawIndexed" => Self::validate_draw_cmd(heap, name, payload, st),
            _ => Ok(Err(("Unsupported", "unknown recorded command"))),
        }
    }
}
