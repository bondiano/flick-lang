//! Shader module, bind group layout, pipeline layout, bind group, and render
//! pipeline simulation for `SimGpu`.

use std::collections::{BTreeMap, BTreeSet};

use flick_core::ir::memory::HostServiceIntrinsic as H;
use flick_vm_core::{Error, Heap, Value};
use flick_vm_stdlib::host::error_format::record_field;
use flick_vm_stdlib::host::graphics_error;

use super::sim_commands::{SimBg, SimPipe};
use super::{BUF_UNIFORM, SimGpu, handle1, handle2, int_field, list_items, non_neg, ok};

const TEX_BINDING: u32 = 1 << 2;
const MAX_WGSL_BYTES: usize = 1024 * 1024;
const UNIFORM_ALIGN: usize = 256;
const MAX_UNIFORM_SIZE: usize = 65536;
const MAX_BIND_GROUPS: usize = 4;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SimBindingKind {
    UniformBuffer,
    Texture2D,
    Sampler,
}

#[derive(Debug)]
struct SimShader {
    device: i64,
    vertex_entries: BTreeSet<String>,
    fragment_entries: BTreeSet<String>,
}

#[derive(Debug)]
struct SimBgl {
    device: i64,
    slots: BTreeMap<u32, SimBindingKind>,
}

#[derive(Debug, Default)]
pub(super) struct SimPipelines {
    shaders: BTreeMap<i64, SimShader>,
    bgls: BTreeMap<i64, SimBgl>,
    pls: BTreeMap<i64, i64>,
    pub(super) bind_groups: BTreeMap<i64, SimBg>,
    pub(super) pipelines: BTreeMap<i64, SimPipe>,
}

impl SimPipelines {
    pub(super) fn live_handles(&self) -> usize {
        self.shaders.len()
            + self.bgls.len()
            + self.pls.len()
            + self.bind_groups.len()
            + self.pipelines.len()
    }

    pub(super) fn close_device(&mut self, device: i64) {
        self.pipelines.retain(|_, p| p.device != device);
        self.bind_groups.retain(|_, b| b.device != device);
        self.pls.retain(|_, d| *d != device);
        self.bgls.retain(|_, b| b.device != device);
        self.shaders.retain(|_, s| s.device != device);
    }
}

fn extract_entries(source: &str, attr: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let mut rest = source;
    while let Some(idx) = rest.find(attr) {
        rest = &rest[idx + attr.len()..];
        if let Some(fn_idx) = rest.find("fn ") {
            let after = rest[fn_idx + 3..].trim_start();
            let name: String = after
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                .collect();
            if !name.is_empty() {
                out.insert(name);
            }
        }
    }
    out
}

fn validate_wgsl_syntax(label: &str, source: &str) -> Result<(), String> {
    if source.trim().is_empty() {
        return Err("WGSL shader source cannot be empty".into());
    }
    if source.len() > MAX_WGSL_BYTES {
        return Err("WGSL shader source exceeds 1 MiB limit".into());
    }
    if source.contains('\0') {
        return Err("WGSL shader source cannot contain null bytes".into());
    }
    let mut depth: i32 = 0;
    for (line_idx, line) in source.lines().enumerate() {
        for ch in line.chars() {
            match ch {
                '{' => depth += 1,
                '}' => {
                    depth -= 1;
                    if depth < 0 {
                        return Err(format!(
                            "shader '{label}' wgsl:{}:1 unexpected '}}'",
                            line_idx + 1
                        ));
                    }
                }
                _ => {}
            }
        }
    }
    if depth != 0 || source.contains("SYNTAX_ERR") || !source.contains("fn ") {
        return Err(format!("shader '{label}' wgsl:1:1 invalid WGSL syntax"));
    }
    Ok(())
}

fn ok_child(heap: &mut Heap, tag: &str, d: i64, id: i64) -> Result<Value, Error> {
    let h = heap.construct(tag, vec![Value::Int64(d), Value::Int64(id)])?;
    ok(heap, h)
}

impl SimGpu {
    pub(super) fn run_pipeline_op(
        &mut self,
        heap: &mut Heap,
        op: H,
        args: &[Value],
    ) -> Result<Value, Error> {
        match op {
            H::GraphicsShaderModuleCreate => self.create_shader(heap, &args[0], &args[1]),
            H::GraphicsShaderModuleDestroy => {
                let (_, id) = handle2(heap, &args[0], "$vm_gpu_shader_module")?;
                self.pipe.shaders.remove(&id);
                Ok(Value::Unit)
            }
            H::GraphicsBindGroupLayoutCreate => self.create_bgl(heap, &args[0], &args[1]),
            H::GraphicsBindGroupLayoutDestroy => {
                let (_, id) = handle2(heap, &args[0], "$vm_gpu_bind_group_layout")?;
                self.pipe.bgls.remove(&id);
                Ok(Value::Unit)
            }
            H::GraphicsPipelineLayoutCreate => self.create_pl(heap, &args[0], &args[1]),
            H::GraphicsPipelineLayoutDestroy => {
                let (_, id) = handle2(heap, &args[0], "$vm_gpu_pipeline_layout")?;
                self.pipe.pls.remove(&id);
                Ok(Value::Unit)
            }
            H::GraphicsBindGroupCreate => self.create_bg(heap, &args[0], &args[1]),
            H::GraphicsBindGroupDestroy => {
                let (_, id) = handle2(heap, &args[0], "$vm_gpu_bind_group")?;
                self.pipe.bind_groups.remove(&id);
                Ok(Value::Unit)
            }
            H::GraphicsRenderPipelineCreate => self.create_pipeline(heap, &args[0], &args[1]),
            H::GraphicsRenderPipelineDestroy => {
                let (_, id) = handle2(heap, &args[0], "$vm_gpu_render_pipeline")?;
                self.pipe.pipelines.remove(&id);
                Ok(Value::Unit)
            }
            _ => panic!("unexpected sim op {op:?}"),
        }
    }

    fn create_shader(
        &mut self,
        heap: &mut Heap,
        dev: &Value,
        desc: &Value,
    ) -> Result<Value, Error> {
        let d = handle1(heap, dev, "$vm_gpu_device")?;
        if !self.devices.contains_key(&d) {
            return graphics_error(heap, "Closed", "closed device");
        }
        let label = heap.string(record_field(heap, desc, "label")?)?.to_owned();
        let source = heap.string(record_field(heap, desc, "source")?)?.to_owned();
        if let Err(msg) = validate_wgsl_syntax(&label, &source) {
            return graphics_error(heap, "Invalid", &msg);
        }
        let id = self.alloc_id();
        self.pipe.shaders.insert(
            id,
            SimShader {
                device: d,
                vertex_entries: extract_entries(&source, "@vertex"),
                fragment_entries: extract_entries(&source, "@fragment"),
            },
        );
        ok_child(heap, "$vm_gpu_shader_module", d, id)
    }

    fn create_bgl(&mut self, heap: &mut Heap, dev: &Value, desc: &Value) -> Result<Value, Error> {
        let d = handle1(heap, dev, "$vm_gpu_device")?;
        if !self.devices.contains_key(&d) {
            return graphics_error(heap, "Closed", "closed device");
        }
        let mut slots = BTreeMap::new();
        for item in list_items(heap, record_field(heap, desc, "entries")?)? {
            let Some(binding) = non_neg(int_field(heap, item, "binding")?) else {
                return graphics_error(heap, "Invalid", "negative binding");
            };
            let kind = match heap.tag(record_field(heap, item, "binding_type")?)? {
                "Vm.Graphics.Core.BindingType.UniformBuffer" => SimBindingKind::UniformBuffer,
                "Vm.Graphics.Core.BindingType.Texture2D" => SimBindingKind::Texture2D,
                "Vm.Graphics.Core.BindingType.SamplerBinding" => SimBindingKind::Sampler,
                _ => return graphics_error(heap, "Unsupported", "unknown binding type"),
            };
            let b = u32::try_from(binding).expect("binding");
            if slots.insert(b, kind).is_some() {
                return graphics_error(heap, "Invalid", "duplicate binding slot");
            }
        }
        let id = self.alloc_id();
        self.pipe.bgls.insert(id, SimBgl { device: d, slots });
        ok_child(heap, "$vm_gpu_bind_group_layout", d, id)
    }

    fn create_pl(&mut self, heap: &mut Heap, dev: &Value, desc: &Value) -> Result<Value, Error> {
        let d = handle1(heap, dev, "$vm_gpu_device")?;
        if !self.devices.contains_key(&d) {
            return graphics_error(heap, "Closed", "closed device");
        }
        let items = list_items(heap, record_field(heap, desc, "bind_group_layouts")?)?;
        if items.len() > MAX_BIND_GROUPS {
            return graphics_error(heap, "Invalid", "too many bind group layouts");
        }
        for item in items {
            let (owner, lid) = handle2(heap, item, "$vm_gpu_bind_group_layout")?;
            if owner != d {
                return graphics_error(heap, "Invalid", "wrong device bind group layout");
            }
            if !self.pipe.bgls.contains_key(&lid) {
                return graphics_error(heap, "Closed", "destroyed bind group layout");
            }
        }
        let id = self.alloc_id();
        self.pipe.pls.insert(id, d);
        ok_child(heap, "$vm_gpu_pipeline_layout", d, id)
    }

    fn check_bg_resource(
        &self,
        heap: &Heap,
        d: i64,
        expected: SimBindingKind,
        res: &Value,
        bg: &mut SimBg,
    ) -> Result<Result<(), (&'static str, &'static str)>, Error> {
        let err = |reason, msg| Ok(Err((reason, msg)));
        match heap.tag(res)? {
            "Vm.Graphics.Core.BindingResource.BufferResource" => {
                if expected != SimBindingKind::UniformBuffer {
                    return err("Invalid", "binding type mismatch");
                }
                let rec = heap.field(res, 0)?;
                let (bo, bid) =
                    handle2(heap, record_field(heap, rec, "buffer")?, "$vm_gpu_buffer")?;
                if bo != d {
                    return err("Invalid", "wrong device buffer");
                }
                let Some(buf) = self.buffers.get(&bid) else {
                    return err("Closed", "destroyed buffer");
                };
                if (buf.usage & BUF_UNIFORM) == 0 {
                    return err("Invalid", "buffer lacks BufferUniform");
                }
                let (Some(off), Some(sz)) = (
                    non_neg(int_field(heap, rec, "offset")?),
                    non_neg(int_field(heap, rec, "size")?),
                ) else {
                    return err("Invalid", "negative buffer binding");
                };
                if sz == 0
                    || !off.is_multiple_of(UNIFORM_ALIGN)
                    || sz > MAX_UNIFORM_SIZE
                    || off.checked_add(sz).is_none_or(|e| e > buf.data.len())
                {
                    return err("Invalid", "invalid uniform buffer range");
                }
                bg.bufs.push(bid);
            }
            "Vm.Graphics.Core.BindingResource.TextureViewResource" => {
                if expected != SimBindingKind::Texture2D {
                    return err("Invalid", "binding type mismatch");
                }
                let (vo, vid) = handle2(heap, heap.field(res, 0)?, "$vm_gpu_texture_view")?;
                if vo != d {
                    return err("Invalid", "wrong device texture view");
                }
                let Some(&(_, tid)) = self.views.get(&vid) else {
                    return err("Closed", "destroyed texture view");
                };
                let Some(tex) = self.textures.get(&tid) else {
                    return err("Closed", "destroyed texture");
                };
                if (tex.usage & TEX_BINDING) == 0 || !tex.copyable {
                    return err("Invalid", "incompatible texture view");
                }
                bg.views.push(vid);
            }
            "Vm.Graphics.Core.BindingResource.SamplerResource" => {
                if expected != SimBindingKind::Sampler {
                    return err("Invalid", "binding type mismatch");
                }
                let (so, sid) = handle2(heap, heap.field(res, 0)?, "$vm_gpu_sampler")?;
                if so != d {
                    return err("Invalid", "wrong device sampler");
                }
                if !self.samplers.contains_key(&sid) {
                    return err("Closed", "destroyed sampler");
                }
                bg.samplers.push(sid);
            }
            _ => return err("Unsupported", "unknown binding resource"),
        }
        Ok(Ok(()))
    }

    fn create_bg(&mut self, heap: &mut Heap, dev: &Value, desc: &Value) -> Result<Value, Error> {
        let d = handle1(heap, dev, "$vm_gpu_device")?;
        if !self.devices.contains_key(&d) {
            return graphics_error(heap, "Closed", "closed device");
        }
        let (owner, lid) = handle2(
            heap,
            record_field(heap, desc, "layout")?,
            "$vm_gpu_bind_group_layout",
        )?;
        if owner != d {
            return graphics_error(heap, "Invalid", "wrong device layout");
        }
        let Some(slots) = self.pipe.bgls.get(&lid).map(|l| l.slots.clone()) else {
            return graphics_error(heap, "Closed", "destroyed layout");
        };
        let mut seen = BTreeSet::new();
        let mut bg = SimBg {
            device: d,
            bufs: vec![],
            views: vec![],
            samplers: vec![],
        };
        for item in list_items(heap, record_field(heap, desc, "entries")?)? {
            let Some(b_raw) = non_neg(int_field(heap, item, "binding")?) else {
                return graphics_error(heap, "Invalid", "negative binding");
            };
            let binding = u32::try_from(b_raw).expect("binding");
            if !seen.insert(binding) {
                return graphics_error(heap, "Invalid", "duplicate binding");
            }
            let Some(&expected) = slots.get(&binding) else {
                return graphics_error(heap, "Invalid", "undeclared binding");
            };
            let res = record_field(heap, item, "resource")?;
            if let Err((reason, msg)) = self.check_bg_resource(heap, d, expected, res, &mut bg)? {
                return graphics_error(heap, reason, msg);
            }
        }
        if seen.len() != slots.len() {
            return graphics_error(heap, "Invalid", "missing binding");
        }
        let id = self.alloc_id();
        self.pipe.bind_groups.insert(id, bg);
        ok_child(heap, "$vm_gpu_bind_group", d, id)
    }

    fn check_vertex_buffers(
        heap: &Heap,
        vertex: &Value,
    ) -> Result<Result<(), (&'static str, &'static str)>, Error> {
        let mut locs = BTreeSet::new();
        for vb in list_items(heap, record_field(heap, vertex, "buffers")?)? {
            let Some(stride) = non_neg(int_field(heap, vb, "array_stride")?) else {
                return Ok(Err(("Invalid", "negative stride")));
            };
            if !stride.is_multiple_of(4) {
                return Ok(Err(("Invalid", "unaligned stride")));
            }
            for attr in list_items(heap, record_field(heap, vb, "attributes")?)? {
                let (Some(off), Some(loc)) = (
                    non_neg(int_field(heap, attr, "offset")?),
                    non_neg(int_field(heap, attr, "shader_location")?),
                ) else {
                    return Ok(Err(("Invalid", "negative vertex attribute")));
                };
                if !off.is_multiple_of(4) || !locs.insert(loc) {
                    return Ok(Err(("Invalid", "invalid vertex attribute")));
                }
            }
        }
        Ok(Ok(()))
    }

    fn create_pipeline(
        &mut self,
        heap: &mut Heap,
        dev: &Value,
        desc: &Value,
    ) -> Result<Value, Error> {
        let d = handle1(heap, dev, "$vm_gpu_device")?;
        if !self.devices.contains_key(&d) {
            return graphics_error(heap, "Closed", "closed device");
        }
        let layout_opt = record_field(heap, desc, "layout")?;
        if heap.tag(layout_opt)? == "Prelude.Option.Some" {
            let (lo, lid) = handle2(heap, heap.field(layout_opt, 0)?, "$vm_gpu_pipeline_layout")?;
            if lo != d {
                return graphics_error(heap, "Invalid", "wrong device pipeline layout");
            }
            if !self.pipe.pls.contains_key(&lid) {
                return graphics_error(heap, "Closed", "destroyed pipeline layout");
            }
        }
        let vertex = record_field(heap, desc, "vertex")?;
        let (vso, vs_id) = handle2(
            heap,
            record_field(heap, vertex, "shader")?,
            "$vm_gpu_shader_module",
        )?;
        if vso != d {
            return graphics_error(heap, "Invalid", "wrong device vertex shader");
        }
        let vs_entry = heap.string(record_field(heap, vertex, "entry_point")?)?;
        let Some(vs_shader) = self.pipe.shaders.get(&vs_id) else {
            return graphics_error(heap, "Closed", "destroyed vertex shader");
        };
        if vs_entry.is_empty() || !vs_shader.vertex_entries.contains(vs_entry) {
            return graphics_error(heap, "Invalid", "absent vertex entry point");
        }
        if let Err((reason, msg)) = Self::check_vertex_buffers(heap, vertex)? {
            return graphics_error(heap, reason, msg);
        }
        let vbufs = list_items(heap, record_field(heap, vertex, "buffers")?)?.len();
        let frag_opt = record_field(heap, desc, "fragment")?;
        let has_frag = heap.tag(frag_opt)? == "Prelude.Option.Some";
        let mut color_count = 0_usize;
        if has_frag {
            let frag = heap.field(frag_opt, 0)?;
            let (fso, fs_id) = handle2(
                heap,
                record_field(heap, frag, "shader")?,
                "$vm_gpu_shader_module",
            )?;
            if fso != d {
                return graphics_error(heap, "Invalid", "wrong device fragment shader");
            }
            let fs_entry = heap.string(record_field(heap, frag, "entry_point")?)?;
            let Some(fs_shader) = self.pipe.shaders.get(&fs_id) else {
                return graphics_error(heap, "Closed", "destroyed fragment shader");
            };
            if fs_entry.is_empty() || !fs_shader.fragment_entries.contains(fs_entry) {
                return graphics_error(heap, "Invalid", "absent fragment entry point");
            }
            let targets = list_items(heap, record_field(heap, frag, "targets")?)?;
            color_count = targets.len();
            if targets.is_empty()
                || targets.iter().any(|t| {
                    record_field(heap, t, "format")
                        .and_then(|f| heap.tag(f))
                        .ok()
                        == Some("Vm.Graphics.Core.TextureFormat.Depth24Plus")
                })
            {
                return graphics_error(heap, "Invalid", "invalid color targets");
            }
        }
        let strip = heap.tag(record_field(
            heap,
            record_field(heap, desc, "primitive")?,
            "topology",
        )?)? == "Vm.Graphics.Core.PrimitiveTopology.TriangleStrip";
        let depth_opt = record_field(heap, desc, "depth_stencil")?;
        let has_depth = heap.tag(depth_opt)? == "Prelude.Option.Some";
        if !has_frag && !has_depth {
            return graphics_error(heap, "Invalid", "pipeline requires fragment or depth");
        }
        if has_depth
            && heap.tag(record_field(heap, heap.field(depth_opt, 0)?, "format")?)?
                != "Vm.Graphics.Core.TextureFormat.Depth24Plus"
        {
            return graphics_error(heap, "Unsupported", "depth format must be Depth24Plus");
        }
        let id = self.alloc_id();
        self.pipe.pipelines.insert(
            id,
            SimPipe {
                device: d,
                vbufs,
                strip,
                color_count,
                has_depth,
            },
        );
        ok_child(heap, "$vm_gpu_render_pipeline", d, id)
    }
}
