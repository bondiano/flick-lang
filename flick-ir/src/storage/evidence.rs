//! An instruction owns its request. Operand positions refer to this instruction's
//! evaluated inputs, never to the address of a descriptor or a nested object.
//! A request is an obligation on a backend, not a certificate issued by a host.

use serde::{Deserialize, Serialize};
use std::mem::discriminant;

use super::{StorageExpr, StorageOp, StorageOwner};

pub const MEMORY_EVIDENCE_VERSION: u8 = 1;

/// The backend confirms that code allocates nothing: `@no_alloc`, and a
/// storage operation that requires [`MemoryProperty::NoAlloc`].
pub const NO_ALLOC_CAPABILITY: &str = "memory.no-alloc";

/// The backend certifies physical host task-stack placement (`#2038`) with no
/// silent heap promotion: native LLVM targets only (not Wasm linear scratch,
/// JS locals, Go fixed arrays, or VM frame vectors).
pub const HOST_STACK_CAPABILITY: &str = "memory.host-stack";

/// Bounded VM frame-area storage (`#2038`), distinct from physical host stack.
pub const VM_FRAME_CAPABILITY: &str = "memory.vm-frame";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum MemoryPlace {
    Managed,
    LinearMemory,
    InternalRam,
    ExternalRam,
    ReadOnlyFlash,
    HostStack,
    VmFrame,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ByteOrder {
    Little,
    Big,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum DeviceDirection {
    ToDevice,
    FromDevice,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum MemoryProperty {
    Readable,
    Writable,
    Location(MemoryPlace),
    Alignment(u32),
    /// Fixed-width binary fields. Extra stride bytes are padding.
    Layout {
        width: u8,
        stride: u32,
        order: ByteOrder,
    },
    Device {
        name: String,
        direction: DeviceDirection,
    },
    NoAlloc,
}

impl MemoryProperty {
    /// Ordinary access is part of the underlying storage instruction. Stronger
    /// requirements need a separate handshake and checks on the actual range.
    pub fn capability(&self) -> Option<&'static str> {
        Some(match self {
            Self::Readable | Self::Writable => return None,
            Self::Location(place) => match place {
                MemoryPlace::Managed => "memory.managed",
                MemoryPlace::LinearMemory => "memory.linear",
                MemoryPlace::InternalRam => "memory.internal-ram",
                MemoryPlace::ExternalRam => "memory.external-ram",
                MemoryPlace::ReadOnlyFlash => "memory.read-only-flash",
                MemoryPlace::HostStack => HOST_STACK_CAPABILITY,
                MemoryPlace::VmFrame => VM_FRAME_CAPABILITY,
            },
            Self::Alignment(_) => "memory.alignment",
            Self::Layout { .. } => "memory.layout",
            Self::Device {
                direction: DeviceDirection::ToDevice,
                ..
            } => "memory.device.send",
            Self::Device {
                direction: DeviceDirection::FromDevice,
                ..
            } => "memory.device.receive",
            Self::NoAlloc => NO_ALLOC_CAPABILITY,
        })
    }

    fn valid(&self) -> bool {
        match self {
            Self::Alignment(n) => n.is_power_of_two(),
            Self::Layout { width, stride, .. } => {
                matches!(width, 1 | 2 | 4) && *stride >= u32::from(*width)
            }
            Self::Device { name, .. } => {
                !name.trim().is_empty() && !name.contains(char::is_control)
            }
            _ => true,
        }
    }
}

/// A range is defined by a specific operation and its operands. Offsets and
/// lengths are evaluated at execution, even when placement is mandatory.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum MemoryRange {
    /// The new payload. `ArrayMake`'s count is operand zero, `ArrayFromList`'s
    /// count is the length of operand zero. Alloc's labels describe its slots.
    Result,
    /// The named field of operand zero.
    Field,
    /// The element of operand zero at the index in operand one.
    Element,
    /// The initialized contents of operand zero, before copying.
    Contents,
}

impl MemoryRange {
    fn of(op: &StorageOp) -> Option<Self> {
        Some(match op {
            StorageOp::Alloc { .. }
            | StorageOp::ArrayMake { .. }
            | StorageOp::ArrayFromList { .. }
            | StorageOp::StackBufferMake { .. } => Self::Result,
            StorageOp::Load { .. } | StorageOp::Store { .. } => Self::Field,
            StorageOp::ArrayLoad { .. }
            | StorageOp::ArrayStore { .. }
            | StorageOp::SlotLoad { .. }
            | StorageOp::SlotStore { .. }
            | StorageOp::StackBufferLoad { .. }
            | StorageOp::StackBufferStore { .. } => Self::Element,
            StorageOp::ArrayToList { .. }
            | StorageOp::SlotToList { .. }
            | StorageOp::StackBufferCopyOut { .. }
            | StorageOp::StackBufferAddr { .. } => Self::Contents,
            _ => return None,
        })
    }
}

/// The operation includes its owner and field. Copying an old request onto
/// another instruction, region or range fails closed.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MemoryEvidence {
    pub version: u8,
    pub operation: StorageOp,
    pub range: MemoryRange,
    pub required: Vec<MemoryProperty>,
    pub preferred: Vec<MemoryProperty>,
}

impl MemoryEvidence {
    /// Baseline access follows the instruction. A caller can add location,
    /// layout, allocation or peripheral obligations independently of it.
    pub fn access(op: &StorageOp) -> Option<Self> {
        let range = MemoryRange::of(op)?;
        let access = match op {
            StorageOp::Load { .. }
            | StorageOp::ArrayLoad { .. }
            | StorageOp::ArrayToList { .. }
            | StorageOp::SlotLoad { .. }
            | StorageOp::SlotToList { .. }
            | StorageOp::StackBufferLoad { .. }
            | StorageOp::StackBufferCopyOut { .. }
            | StorageOp::StackBufferAddr { .. } => MemoryProperty::Readable,
            _ => MemoryProperty::Writable,
        };
        Some(Self {
            version: MEMORY_EVIDENCE_VERSION,
            operation: op.clone(),
            range,
            required: vec![access],
            preferred: vec![],
        })
    }

    /// Substitute the same bound region as specialization of the instruction.
    /// Never rebind evidence for an unrelated owner.
    pub fn rename_region(&mut self, from: &str, to: &str) {
        let (StorageOp::Alloc { owner, .. }
        | StorageOp::Load { owner, .. }
        | StorageOp::Store { owner, .. }
        | StorageOp::ArrayMake { owner }
        | StorageOp::ArrayFromList { owner }
        | StorageOp::ArrayLoad { owner }
        | StorageOp::ArrayStore { owner }
        | StorageOp::ArrayToList { owner }
        | StorageOp::SlotLoad { owner }
        | StorageOp::SlotStore { owner }
        | StorageOp::SlotToList { owner }
        | StorageOp::StackBufferMake { owner, .. }
        | StorageOp::StackBufferLoad { owner }
        | StorageOp::StackBufferStore { owner }
        | StorageOp::StackBufferCopyOut { owner }
        | StorageOp::StackBufferAddr { owner }) = &mut self.operation
        else {
            return;
        };
        if let StorageOwner::Local(region) = owner
            && region == from
        {
            to.clone_into(region);
        }
    }

    pub fn validate(&self, op: &StorageOp) -> Result<(), &'static str> {
        if self.version != MEMORY_EVIDENCE_VERSION {
            return Err("unsupported memory evidence version");
        }
        let Some(expected) = Self::access(op) else {
            return Err("memory evidence needs a payload operation");
        };
        if self.operation != *op || expected.range != self.range {
            return Err("memory evidence belongs to another operation, owner or range");
        }
        if self.required.iter().any(|property| {
            matches!(
                property,
                MemoryProperty::Readable | MemoryProperty::Writable
            ) && *property != expected.required[0]
        }) {
            return Err("memory access right is not supplied by this operation");
        }
        if !self.required.contains(&expected.required[0]) {
            return Err("memory evidence omits the operation's access right");
        }
        let mut kinds = Vec::new();
        for property in self.required.iter().chain(&self.preferred) {
            if !property.valid() {
                return Err("invalid alignment, layout or device in memory evidence");
            }
            let kind = discriminant(property);
            if kinds.contains(&kind) {
                return Err("duplicate or conflicting memory property");
            }
            kinds.push(kind);
        }
        let has = |p| self.required.contains(&p);
        if has(MemoryProperty::Location(MemoryPlace::ReadOnlyFlash))
            && (has(MemoryProperty::Writable)
                || self.required.iter().any(|p| {
                    matches!(
                        p,
                        MemoryProperty::Device {
                            direction: DeviceDirection::FromDevice,
                            ..
                        }
                    )
                }))
        {
            return Err("read-only flash cannot be a write destination");
        }
        if has(MemoryProperty::NoAlloc)
            && matches!(
                op,
                StorageOp::Alloc { .. }
                    | StorageOp::ArrayMake { .. }
                    | StorageOp::ArrayFromList { .. }
                    | StorageOp::ArrayToList { .. }
                    | StorageOp::SlotToList { .. }
                    | StorageOp::StackBufferCopyOut { .. }
            )
        {
            return Err("an allocating operation cannot satisfy no-alloc");
        }
        Ok(())
    }
}

impl StorageExpr {
    /// Used also by direct component and VM paths, which can run without the
    /// driver's full typed-IR validator.
    pub fn validate_memory(&self) -> Result<(), &'static str> {
        if let Some(evidence) = &self.evidence {
            if self.operands.len() != self.op.arity() {
                return Err("missing range operands for memory evidence");
            }
            evidence.validate(&self.op)?;
        }
        Ok(())
    }
}
