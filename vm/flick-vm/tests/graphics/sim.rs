//! Deterministic in-memory GPU resource simulator for `Recorder`-based tests
//! on both Reference and Engine tiers without requiring a physical adapter.

#[path = "sim_commands.rs"]
mod sim_commands;
#[path = "sim_pipelines.rs"]
mod sim_pipelines;
#[path = "sim_tex.rs"]
mod sim_tex;

use std::collections::BTreeMap;

use flick_core::ir::Lit;
use flick_core::ir::memory::HostServiceIntrinsic as H;
use flick_vm_core::{Data, Error, Heap, Value};
use flick_vm_stdlib::host::error_format::record_field;
use flick_vm_stdlib::host::graphics_error;

pub(super) const COPY_ALIGN: usize = 4;
pub(super) const ROW_ALIGN: usize = 256;

pub(super) const BUF_VERTEX: u32 = 1 << 0;
pub(super) const BUF_INDEX: u32 = 1 << 1;
pub(super) const BUF_UNIFORM: u32 = 1 << 2;
pub(super) const BUF_COPY_SRC: u32 = 1 << 3;
pub(super) const BUF_COPY_DST: u32 = 1 << 4;
pub(super) const BUF_MAP_READ: u32 = 1 << 5;

#[derive(Debug)]
pub(super) struct SimBuffer {
    pub(super) device: i64,
    pub(super) usage: u32,
    pub(super) data: Vec<u8>,
}

#[derive(Debug)]
pub(super) struct SimTexture {
    pub(super) device: i64,
    pub(super) width: usize,
    pub(super) height: usize,
    pub(super) mips: usize,
    pub(super) bpp: usize,
    pub(super) copyable: bool,
    pub(super) usage: u32,
    pub(super) bytes: u64,
    pub(super) levels: Vec<Vec<u8>>,
}

#[derive(Debug)]
pub(super) struct SimReadback {
    pub(super) device: i64,
    pub(super) data: Vec<u8>,
    pub(super) staging: u64,
}

#[derive(Debug)]
pub(crate) struct SimGpu {
    next_id: i64,
    pub(crate) budget_bytes: u64,
    pub(super) devices: BTreeMap<i64, bool>,
    pub(super) buffers: BTreeMap<i64, SimBuffer>,
    pub(super) textures: BTreeMap<i64, SimTexture>,
    pub(super) views: BTreeMap<i64, (i64, i64)>,
    pub(super) samplers: BTreeMap<i64, i64>,
    pub(super) readbacks: BTreeMap<i64, SimReadback>,
    pipe: sim_pipelines::SimPipelines,
    pub(crate) cmds: sim_commands::SimCommands,
    pub(super) persistent: u64,
    pub(super) staging: u64,
}

impl Default for SimGpu {
    fn default() -> Self {
        Self {
            next_id: 1,
            budget_bytes: 1 << 30,
            devices: BTreeMap::new(),
            buffers: BTreeMap::new(),
            textures: BTreeMap::new(),
            views: BTreeMap::new(),
            samplers: BTreeMap::new(),
            readbacks: BTreeMap::new(),
            pipe: sim_pipelines::SimPipelines::default(),
            cmds: sim_commands::SimCommands::default(),
            persistent: 0,
            staging: 0,
        }
    }
}

impl SimGpu {
    pub(crate) fn with_budget(budget_bytes: u64) -> Self {
        Self {
            budget_bytes,
            ..Self::default()
        }
    }

    pub(crate) fn live_handles(&self) -> usize {
        self.devices.len()
            + self.buffers.len()
            + self.textures.len()
            + self.views.len()
            + self.samplers.len()
            + self.pipe.live_handles()
            + self.readbacks.len()
    }

    pub(crate) const fn persistent_bytes(&self) -> u64 {
        self.persistent
    }

    pub(crate) const fn staging_bytes(&self) -> u64 {
        self.staging
    }

    pub(super) fn alloc_id(&mut self) -> i64 {
        let id = self.next_id;
        self.next_id += 1;
        id
    }

    pub(super) fn check_budget(&self, add: u64) -> bool {
        self.persistent
            .saturating_add(self.staging)
            .checked_add(add)
            .is_some_and(|total| total <= self.budget_bytes)
    }

    pub(crate) fn open_device(&mut self) -> i64 {
        let id = self.alloc_id();
        self.devices.insert(id, true);
        id
    }

    pub(crate) fn close_device(&mut self, id: i64) {
        self.devices.remove(&id);
        let removed_bufs: u64 = self
            .buffers
            .values()
            .filter(|b| b.device == id)
            .map(|b| b.data.len() as u64)
            .sum();
        self.buffers.retain(|_, b| b.device != id);
        let removed_texs: u64 = self
            .textures
            .values()
            .filter(|t| t.device == id)
            .map(|t| t.bytes)
            .sum();
        self.textures.retain(|_, t| t.device != id);
        self.views.retain(|_, (d, _)| *d != id);
        self.samplers.retain(|_, d| *d != id);
        self.pipe.close_device(id);
        self.cmds.close_device(id);
        let removed_rb: u64 = self
            .readbacks
            .values()
            .filter(|r| r.device == id)
            .map(|r| r.staging)
            .sum();
        self.readbacks.retain(|_, r| r.device != id);
        self.persistent = self
            .persistent
            .saturating_sub(removed_bufs.saturating_add(removed_texs));
        self.staging = self.staging.saturating_sub(removed_rb);
    }

    pub(crate) fn run(
        &mut self,
        heap: &mut Heap,
        op: H,
        args: &[Value],
        pending: bool,
    ) -> Result<Value, Error> {
        match op {
            H::GraphicsInfo => self.info(heap, &args[0]),
            H::GraphicsQueue => {
                let d = handle1(heap, &args[0], "$vm_gpu_device")?;
                if !self.devices.contains_key(&d) {
                    return graphics_error(heap, "Closed", "closed device");
                }
                let q = heap.construct("$vm_gpu_queue", vec![Value::Int64(d)])?;
                ok(heap, q)
            }
            H::GraphicsBufferCreate => self.create_buffer(heap, &args[0], &args[1]),
            H::GraphicsBufferDestroy => {
                let (_, id) = handle2(heap, &args[0], "$vm_gpu_buffer")?;
                if let Some(b) = self.buffers.remove(&id) {
                    self.persistent = self.persistent.saturating_sub(b.data.len() as u64);
                }
                Ok(Value::Unit)
            }
            H::GraphicsBufferWrite => self.write_buffer(heap, args),
            H::GraphicsBufferCopy => self.copy_buffer(heap, args),
            H::GraphicsBufferRead => self.read_buffer(heap, args),
            H::GraphicsTextureCreate => self.create_texture(heap, &args[0], &args[1]),
            H::GraphicsTextureDestroy => {
                let (_, id) = handle2(heap, &args[0], "$vm_gpu_texture")?;
                if let Some(t) = self.textures.remove(&id) {
                    self.persistent = self.persistent.saturating_sub(t.bytes);
                    self.views.retain(|_, (_, tid)| *tid != id);
                }
                Ok(Value::Unit)
            }
            H::GraphicsTextureWrite => self.write_texture(heap, args),
            H::GraphicsTextureRead => self.read_texture(heap, args),
            H::GraphicsBufferToTexture => self.copy_buf_tex(heap, args, true),
            H::GraphicsTextureToBuffer => self.copy_buf_tex(heap, args, false),
            H::GraphicsTextureViewCreate => {
                self.create_texture_view(heap, &args[0], &args[1], &args[2])
            }
            H::GraphicsTextureViewDestroy => {
                let (_, id) = handle2(heap, &args[0], "$vm_gpu_texture_view")?;
                self.views.remove(&id);
                Ok(Value::Unit)
            }
            H::GraphicsSamplerCreate => self.create_sampler(heap, &args[0]),
            H::GraphicsSamplerDestroy => {
                let (_, id) = handle2(heap, &args[0], "$vm_gpu_sampler")?;
                self.samplers.remove(&id);
                Ok(Value::Unit)
            }
            H::GraphicsReadbackPoll => self.poll_readback(heap, &args[0], pending),
            H::GraphicsReadbackCancel => {
                let (_, id) = handle2(heap, &args[0], "$vm_gpu_readback")?;
                if let Some(rb) = self.readbacks.remove(&id) {
                    self.staging = self.staging.saturating_sub(rb.staging);
                }
                Ok(Value::Unit)
            }
            _ => {
                if let Some(res) = self.try_run_command_op(heap, op, args, pending) {
                    return res;
                }
                self.run_pipeline_op(heap, op, args)
            }
        }
    }

    fn info(&self, heap: &mut Heap, dev: &Value) -> Result<Value, Error> {
        let d = handle1(heap, dev, "$vm_gpu_device")?;
        if !self.devices.contains_key(&d) {
            return graphics_error(heap, "Closed", "closed device");
        }
        let adapter = heap.literal(&Lit::String("SimAdapter".into()))?;
        let backend = heap.literal(&Lit::String("Sim".into()))?;
        let features = heap.construct("$list", vec![])?;
        let rec = heap.allocate_record(vec![
            ("adapter".into(), adapter),
            ("backend".into(), backend),
            ("features".into(), features),
            ("max_buffer_size".into(), Value::Int(16 * 1024 * 1024)),
            ("max_texture_dimension_2d".into(), Value::Int(8192)),
            ("max_uniform_buffer_binding_size".into(), Value::Int(65536)),
            (
                "min_uniform_buffer_offset_alignment".into(),
                Value::Int(256),
            ),
        ]);
        ok(heap, rec)
    }

    fn create_buffer(
        &mut self,
        heap: &mut Heap,
        dev: &Value,
        desc: &Value,
    ) -> Result<Value, Error> {
        let d = handle1(heap, dev, "$vm_gpu_device")?;
        if !self.devices.contains_key(&d) {
            return graphics_error(heap, "Closed", "closed device");
        }
        let size = int_field(heap, desc, "size")?;
        if size <= 0 {
            return graphics_error(heap, "Invalid", "buffer size must be positive");
        }
        let mut usage = 0_u32;
        for item in list_items(heap, record_field(heap, desc, "usage")?)? {
            usage |= match heap.tag(item)? {
                "Vm.Graphics.Core.BufferUsage.BufferVertex" => BUF_VERTEX,
                "Vm.Graphics.Core.BufferUsage.BufferIndex" => BUF_INDEX,
                "Vm.Graphics.Core.BufferUsage.BufferUniform" => BUF_UNIFORM,
                "Vm.Graphics.Core.BufferUsage.BufferCopySrc" => BUF_COPY_SRC,
                "Vm.Graphics.Core.BufferUsage.BufferCopyDst" => BUF_COPY_DST,
                "Vm.Graphics.Core.BufferUsage.BufferMapRead" => BUF_MAP_READ,
                _ => return graphics_error(heap, "Invalid", "unknown buffer usage"),
            };
        }
        if usage == 0 {
            return graphics_error(heap, "Invalid", "buffer usage cannot be empty");
        }
        if (usage & BUF_MAP_READ) != 0 && (usage & !(BUF_MAP_READ | BUF_COPY_DST)) != 0 {
            return graphics_error(heap, "Invalid", "invalid BufferMapRead usage combination");
        }
        let size_u = size.unsigned_abs() as usize;
        if !self.check_budget(size_u as u64) {
            return graphics_error(heap, "OutOfMemory", "graphics memory budget exhausted");
        }
        let id = self.alloc_id();
        self.persistent += size_u as u64;
        self.buffers.insert(
            id,
            SimBuffer {
                device: d,
                usage,
                data: vec![0; size_u],
            },
        );
        let h = heap.construct("$vm_gpu_buffer", vec![Value::Int64(d), Value::Int64(id)])?;
        ok(heap, h)
    }

    fn write_buffer(&mut self, heap: &mut Heap, args: &[Value]) -> Result<Value, Error> {
        let d = handle1(heap, &args[0], "$vm_gpu_device")?;
        if !self.devices.contains_key(&d) {
            return graphics_error(heap, "Closed", "closed device");
        }
        let (owner, id) = handle2(heap, &args[1], "$vm_gpu_buffer")?;
        if owner != d {
            return graphics_error(heap, "Invalid", "wrong device");
        }
        let Value::Int(off) = args[2] else {
            return graphics_error(heap, "Invalid", "expected int offset");
        };
        let bytes = heap.bytes(&args[3])?.to_vec();
        let Some(buf) = self.buffers.get_mut(&id) else {
            return graphics_error(heap, "Closed", "destroyed buffer");
        };
        if (buf.usage & BUF_COPY_DST) == 0 {
            return graphics_error(heap, "Invalid", "buffer lacks BufferCopyDst");
        }
        let Some(off) = non_neg(off) else {
            return graphics_error(heap, "Invalid", "negative offset");
        };
        if !off.is_multiple_of(COPY_ALIGN) || !bytes.len().is_multiple_of(COPY_ALIGN) {
            return graphics_error(heap, "Invalid", "unaligned buffer write");
        }
        if off
            .checked_add(bytes.len())
            .is_none_or(|e| e > buf.data.len())
        {
            return graphics_error(heap, "Invalid", "buffer write out of bounds");
        }
        buf.data[off..off + bytes.len()].copy_from_slice(&bytes);
        self.cmds.write_buffer_sizes.push(bytes.len());
        ok(heap, Value::Unit)
    }

    fn copy_buffer(&mut self, heap: &mut Heap, args: &[Value]) -> Result<Value, Error> {
        let d = handle1(heap, &args[0], "$vm_gpu_device")?;
        if !self.devices.contains_key(&d) {
            return graphics_error(heap, "Closed", "closed device");
        }
        let (o1, src_id) = handle2(heap, &args[1], "$vm_gpu_buffer")?;
        let (o2, dst_id) = handle2(heap, &args[2], "$vm_gpu_buffer")?;
        if o1 != d || o2 != d {
            return graphics_error(heap, "Invalid", "wrong device");
        }
        if src_id == dst_id {
            return graphics_error(heap, "Invalid", "cannot copy buffer into itself");
        }
        let (Some(so), Some(do_), Some(sz)) = (
            non_neg(int_field(heap, &args[3], "src_offset")?),
            non_neg(int_field(heap, &args[3], "dst_offset")?),
            non_neg(int_field(heap, &args[3], "size")?),
        ) else {
            return graphics_error(heap, "Invalid", "negative copy parameter");
        };
        if !so.is_multiple_of(COPY_ALIGN)
            || !do_.is_multiple_of(COPY_ALIGN)
            || !sz.is_multiple_of(COPY_ALIGN)
        {
            return graphics_error(heap, "Invalid", "unaligned buffer copy");
        }
        let slice = {
            let Some(src) = self.buffers.get(&src_id) else {
                return graphics_error(heap, "Closed", "destroyed src");
            };
            if (src.usage & BUF_COPY_SRC) == 0 {
                return graphics_error(heap, "Invalid", "src lacks BufferCopySrc");
            }
            if so.checked_add(sz).is_none_or(|e| e > src.data.len()) {
                return graphics_error(heap, "Invalid", "src copy oob");
            }
            src.data[so..so + sz].to_vec()
        };
        let Some(dst) = self.buffers.get_mut(&dst_id) else {
            return graphics_error(heap, "Closed", "destroyed dst");
        };
        if (dst.usage & BUF_COPY_DST) == 0 {
            return graphics_error(heap, "Invalid", "dst lacks BufferCopyDst");
        }
        if do_.checked_add(sz).is_none_or(|e| e > dst.data.len()) {
            return graphics_error(heap, "Invalid", "dst copy oob");
        }
        dst.data[do_..do_ + sz].copy_from_slice(&slice);
        ok(heap, Value::Unit)
    }

    fn read_buffer(&mut self, heap: &mut Heap, args: &[Value]) -> Result<Value, Error> {
        let d = handle1(heap, &args[0], "$vm_gpu_device")?;
        if !self.devices.contains_key(&d) {
            return graphics_error(heap, "Closed", "closed device");
        }
        let (owner, id) = handle2(heap, &args[1], "$vm_gpu_buffer")?;
        if owner != d {
            return graphics_error(heap, "Invalid", "wrong device");
        }
        let (Some(off), Some(sz)) = (
            non_neg(int_field(heap, &args[2], "offset")?),
            non_neg(int_field(heap, &args[2], "size")?),
        ) else {
            return graphics_error(heap, "Invalid", "negative read range");
        };
        if !off.is_multiple_of(COPY_ALIGN) || !sz.is_multiple_of(COPY_ALIGN) {
            return graphics_error(heap, "Invalid", "unaligned read range");
        }
        let (data, staging) = {
            let Some(buf) = self.buffers.get(&id) else {
                return graphics_error(heap, "Closed", "destroyed buffer");
            };
            if (buf.usage & (BUF_COPY_SRC | BUF_MAP_READ)) == 0 {
                return graphics_error(heap, "Invalid", "buffer lacks readback usage");
            }
            if off.checked_add(sz).is_none_or(|e| e > buf.data.len()) {
                return graphics_error(heap, "Invalid", "read range oob");
            }
            let staging = if (buf.usage & BUF_COPY_SRC) != 0 {
                sz as u64
            } else {
                0
            };
            (buf.data[off..off + sz].to_vec(), staging)
        };
        if !self.check_budget(staging) {
            return graphics_error(heap, "OutOfMemory", "staging budget exhausted");
        }
        let rb_id = self.alloc_id();
        self.staging += staging;
        self.readbacks.insert(
            rb_id,
            SimReadback {
                device: d,
                data,
                staging,
            },
        );
        let h = heap.construct(
            "$vm_gpu_readback",
            vec![Value::Int64(d), Value::Int64(rb_id)],
        )?;
        ok(heap, h)
    }

    fn poll_readback(
        &mut self,
        heap: &mut Heap,
        handle: &Value,
        pending: bool,
    ) -> Result<Value, Error> {
        let (d, id) = handle2(heap, handle, "$vm_gpu_readback")?;
        if !self.devices.contains_key(&d) || !self.readbacks.contains_key(&id) {
            return graphics_error(heap, "Closed", "closed readback");
        }
        if pending {
            let none = heap.construct("Prelude.Option.None", vec![])?;
            return ok(heap, none);
        }
        let rb = self.readbacks.remove(&id).expect("checked");
        self.staging = self.staging.saturating_sub(rb.staging);
        let bytes = heap.allocate(Data::Bytes(rb.data.into()));
        let some = heap.construct("Prelude.Option.Some", vec![bytes])?;
        ok(heap, some)
    }
}

pub(super) fn ok(heap: &mut Heap, val: Value) -> Result<Value, Error> {
    heap.construct("Prelude.Result.Ok", vec![val])
}

pub(super) fn handle1(heap: &Heap, val: &Value, expected: &str) -> Result<i64, Error> {
    assert_eq!(heap.tag(val)?, expected);
    match heap.field(val, 0)? {
        Value::Int64(id) => Ok(*id),
        _ => panic!("expected Int64"),
    }
}

pub(super) fn handle2(heap: &Heap, val: &Value, expected: &str) -> Result<(i64, i64), Error> {
    assert_eq!(heap.tag(val)?, expected);
    match (heap.field(val, 0)?, heap.field(val, 1)?) {
        (Value::Int64(a), Value::Int64(b)) => Ok((*a, *b)),
        _ => panic!("expected Int64 pair"),
    }
}

pub(super) fn non_neg(value: i32) -> Option<usize> {
    usize::try_from(value).ok()
}

pub(super) fn int_field(heap: &Heap, rec: &Value, name: &str) -> Result<i32, Error> {
    match record_field(heap, rec, name)? {
        Value::Int(n) => Ok(*n),
        _ => panic!("expected Int field {name}"),
    }
}

pub(super) fn list_items<'a>(heap: &'a Heap, val: &Value) -> Result<&'a [Value], Error> {
    let Value::Object(tok) = val else {
        return Err(Error::ExpectedObject);
    };
    match &heap.object(tok.id())?.data {
        Data::Tagged { fields, .. } => Ok(fields),
        _ => Err(Error::ExpectedObject),
    }
}
