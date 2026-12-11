//! Operations on checked mutable storage. Operands are evaluated once, left to right.
//! Layout evidence uses reserved IR type constructors so substitution and type-table
//! interning preserve both the owner and every slot mode through polymorphic calls.

use std::collections::BTreeSet;

use serde::{Deserialize, Serialize};

use crate::{Expr, IrType, TypeInterner, TypeRef};

/// Impossible as a Flick module name.
const STORAGE: &str = "$storage";

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum StorageOwner {
    /// A generative local-state region, or its parameter in a helper.
    Local(String),
    /// A mutable object confined to its logical execution owner.
    Confined,
    /// An owner that can be transferred or loaned.
    Exclusive,
    /// Shared storage supports only explicit ordered accesses to its atomic slots.
    Shared,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum StorageFieldMode {
    Plain,
    Mutable,
    Atomic,
    /// A snapshot slot whose identity changes on every publication.
    Publication,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum StorageOrder {
    Relaxed,
    Acquire,
    Release,
    AcqRel,
    SeqCst,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum AtomicAccess {
    Load(StorageOrder),
    Store(StorageOrder),
    FetchAdd(StorageOrder),
    CompareExchange {
        success: StorageOrder,
        failure: StorageOrder,
    },
    /// Read a value together with its opaque publication identity.
    Observe(StorageOrder),
    /// Publish a fresh identity, including when the payload is equal.
    Publish(StorageOrder),
    /// Compare the observed publication identity, then publish the new value.
    ComparePublish {
        success: StorageOrder,
        failure: StorageOrder,
    },
}

impl AtomicAccess {
    pub(crate) fn valid_order(self) -> bool {
        use StorageOrder::{AcqRel, Acquire, Relaxed, Release, SeqCst};
        match self {
            Self::Load(order) | Self::Observe(order) => matches!(order, Relaxed | Acquire | SeqCst),
            Self::Store(order) | Self::Publish(order) => {
                matches!(order, Relaxed | Release | SeqCst)
            }
            Self::FetchAdd(_) => true,
            Self::CompareExchange { success, failure }
            | Self::ComparePublish { success, failure } => match failure {
                Relaxed => true,
                Acquire => matches!(success, Acquire | AcqRel | SeqCst),
                SeqCst => success == SeqCst,
                Release | AcqRel => false,
            },
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum StorageOp {
    /// The one body runs in a fresh lexical region.
    Region {
        region: String,
    },
    /// A function's checked local-state effect supplies the named region.
    RegionParam {
        region: String,
    },
    /// One initializer per label, in source order. The result type gives the slot modes.
    Alloc {
        owner: StorageOwner,
        labels: Vec<String>,
    },
    Load {
        owner: StorageOwner,
        field: String,
    },
    /// Receiver precedes value. The result is Unit.
    Store {
        owner: StorageOwner,
        field: String,
    },
    /// Consume the exclusive input and transfer its owner contract unchanged.
    Transfer,
    /// Local code in a pure or Sync context that raises or handles typed
    /// errors. It never suspends and leaves no error unhandled, so its one
    /// operand runs to completion here, taking its runtime steps at once.
    AtOnce,
    /// A fresh fixed-length array of the owner: the length, at least 0, and
    /// the value of every element, evaluated once.
    ArrayMake {
        owner: StorageOwner,
    },
    /// A fresh array of the owner holding the elements of a list.
    ArrayFromList {
        owner: StorageOwner,
    },
    /// The length of an array, fixed when it is made.
    ArrayLength,
    /// The array, then an index in its bounds, which the caller checked.
    ArrayLoad {
        owner: StorageOwner,
    },
    /// The array, an index in its bounds, then the value. The result is Unit.
    ArrayStore {
        owner: StorageOwner,
    },
    /// An independent list of the array's current elements.
    ArrayToList {
        owner: StorageOwner,
    },
    /// Run a synchronous callback with a loan scoped to its parameter.
    Borrow {
        region: String,
    },
    /// The receiver, then the expected and new values as required by the access.
    Atomic {
        owner: StorageOwner,
        field: String,
        access: AtomicAccess,
    },
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct StorageExpr {
    pub op: StorageOp,
    pub operands: Vec<Expr>,
}

impl StorageOp {
    /// Capability required of each backend that receives this instruction.
    pub fn capability(&self) -> &'static str {
        match self {
            Self::Region { .. } | Self::RegionParam { .. } | Self::AtOnce | Self::ArrayLength => {
                "storage.local"
            }
            Self::Alloc { owner, .. }
            | Self::Load { owner, .. }
            | Self::Store { owner, .. }
            | Self::ArrayMake { owner }
            | Self::ArrayFromList { owner }
            | Self::ArrayLoad { owner }
            | Self::ArrayStore { owner }
            | Self::ArrayToList { owner } => match owner {
                StorageOwner::Local(_) => "storage.local",
                StorageOwner::Confined => "storage.confined",
                StorageOwner::Exclusive => "storage.exclusive",
                StorageOwner::Shared => "storage.atomic",
            },
            Self::Atomic {
                access:
                    AtomicAccess::Observe(_)
                    | AtomicAccess::Publish(_)
                    | AtomicAccess::ComparePublish { .. },
                ..
            } => "storage.publication",
            Self::Atomic { .. } => "storage.atomic",
            Self::Transfer => "storage.transfer",
            Self::Borrow { .. } => "storage.borrow",
        }
    }

    /// Whether this is an operation on a local array.
    pub fn is_array(&self) -> bool {
        matches!(
            self,
            Self::ArrayMake { .. }
                | Self::ArrayFromList { .. }
                | Self::ArrayLength
                | Self::ArrayLoad { .. }
                | Self::ArrayStore { .. }
                | Self::ArrayToList { .. }
        )
    }

    /// Whether this instruction is supported on single-owner private storage
    /// handles (`Local`, `Confined`, `Exclusive`) by the JS, Go, and VM
    /// backends, including per-slot atomic loads.
    pub fn is_private_operation(&self) -> bool {
        match self {
            Self::Region { .. }
            | Self::RegionParam { .. }
            | Self::Borrow { .. }
            | Self::AtOnce
            | Self::ArrayLength => true,
            Self::Alloc { owner, .. }
            | Self::Load { owner, .. }
            | Self::Store { owner, .. }
            | Self::ArrayMake { owner }
            | Self::ArrayFromList { owner }
            | Self::ArrayLoad { owner }
            | Self::ArrayStore { owner }
            | Self::ArrayToList { owner }
            | Self::Atomic {
                owner,
                access: AtomicAccess::Load(_),
                ..
            } => !matches!(owner, StorageOwner::Shared),
            Self::Transfer | Self::Atomic { .. } => false,
        }
    }

    pub(crate) fn arity(&self) -> usize {
        match self {
            Self::Region { .. }
            | Self::RegionParam { .. }
            | Self::Load { .. }
            | Self::Transfer
            | Self::AtOnce
            | Self::ArrayFromList { .. }
            | Self::ArrayLength
            | Self::ArrayToList { .. }
            | Self::Atomic {
                access: AtomicAccess::Load(_) | AtomicAccess::Observe(_),
                ..
            } => 1,
            Self::Alloc { labels, .. } => labels.len(),
            Self::ArrayMake { .. }
            | Self::ArrayLoad { .. }
            | Self::Store { .. }
            | Self::Borrow { .. }
            | Self::Atomic {
                access:
                    AtomicAccess::Store(_) | AtomicAccess::Publish(_) | AtomicAccess::FetchAdd(_),
                ..
            } => 2,
            Self::ArrayStore { .. }
            | Self::Atomic {
                access: AtomicAccess::CompareExchange { .. } | AtomicAccess::ComparePublish { .. },
                ..
            } => 3,
        }
    }
}

impl TypeInterner {
    /// Opaque witness returned by an atomic observation. CAS on a publication
    /// requires this witness rather than a previously read payload.
    pub fn storage_publication(&mut self, value: TypeRef) -> TypeRef {
        self.named(STORAGE, "Publication", vec![value])
    }

    /// Construct the layout carried by a checked handle, including the region
    /// parameter in substitution and preserving plain, mutable and atomic slots.
    pub fn storage_handle(
        &mut self,
        owner: StorageOwner,
        fields: Vec<(String, StorageFieldMode, TypeRef)>,
    ) -> TypeRef {
        self.storage_handle_with_tail(owner, fields, None)
    }

    /// Construct a checked storage handle layout, optionally open with a row tail.
    pub fn storage_handle_with_tail(
        &mut self,
        owner: StorageOwner,
        fields: Vec<(String, StorageFieldMode, TypeRef)>,
        tail: Option<String>,
    ) -> TypeRef {
        let fields = fields
            .into_iter()
            .map(|(label, mode, ty)| {
                let slot = match mode {
                    StorageFieldMode::Plain => ty,
                    StorageFieldMode::Mutable => self.named(STORAGE, "MutableSlot", vec![ty]),
                    StorageFieldMode::Atomic => self.named(STORAGE, "AtomicSlot", vec![ty]),
                    StorageFieldMode::Publication => {
                        self.named(STORAGE, "PublicationSlot", vec![ty])
                    }
                };
                (label, slot)
            })
            .collect();
        let row = self.record(fields, tail);
        match owner {
            StorageOwner::Local(region) => {
                let r = self.var(region);
                self.named(STORAGE, "Local", vec![r, row])
            }
            StorageOwner::Confined => self.named(STORAGE, "Confined", vec![row]),
            StorageOwner::Exclusive => self.named(STORAGE, "Exclusive", vec![row]),
            StorageOwner::Shared => self.named(STORAGE, "Shared", vec![row]),
        }
    }
}

/// Abstract payloads can be forwarded without granting field access.
pub(crate) fn local_region(ty: &IrType) -> Option<&str> {
    let IrType::Named { module, name, args } = ty else {
        return None;
    };
    let [region, _] = args.as_slice() else {
        return None;
    };
    let IrType::Var(region) = &**region else {
        return None;
    };
    (module == STORAGE && name == "Local").then_some(region)
}

fn is_exclusive_var(ty: &IrType) -> bool {
    matches!(
        ty,
        IrType::Named { module, name, args }
            if module == STORAGE
                && name == "Exclusive"
                && matches!(args.as_slice(), [arg] if matches!(&**arg, IrType::Var(_)))
    )
}

pub(crate) fn is_storage_handle(ty: &IrType) -> bool {
    local_region(ty).is_some() || is_exclusive_var(ty) || StorageLayout::from_type(ty).is_some()
}

/// In a standalone type argument a mutable record carries its confined owner.
/// A Local or Exclusive handle already supplies an owner, so substitute its
/// unqualified layout.
pub(crate) fn substitute_local_payload(original: &IrType, args: &mut [TypeRef]) {
    let IrType::Named { args: previous, .. } = original else {
        return;
    };
    let payload = if local_region(original).is_some()
        && matches!(&*previous[1], IrType::Var(_))
        && let [_, payload] = args
    {
        payload
    } else if is_exclusive_var(original)
        && let [payload] = args
    {
        payload
    } else {
        return;
    };
    if let IrType::Named {
        module,
        name,
        args: wrapped,
    } = &**payload
        && module == STORAGE
        && name == "Confined"
        && let [row] = wrapped.as_slice()
        && matches!(&**row, IrType::Record { .. })
    {
        *payload = row.clone();
    }
}

pub(crate) fn malformed_storage_type(ty: &IrType) -> bool {
    let IrType::Named { module, name, args } = ty else {
        return false;
    };
    if module != STORAGE {
        return false;
    }
    match name.as_str() {
        "Local" if local_region(ty).is_some() && matches!(&*args[1], IrType::Var(_)) => false,
        "Exclusive" if is_exclusive_var(ty) => false,
        "AtomicSlot" | "MutableSlot" | "PublicationSlot" | "Publication" => args.len() != 1,
        _ => StorageLayout::from_type(ty).is_none(),
    }
}

pub struct StorageLayout<'a> {
    pub owner: StorageOwner,
    pub fields: &'a [(String, TypeRef)],
    pub tail: Option<&'a str>,
}

impl<'a> StorageLayout<'a> {
    pub fn from_type(ty: &'a IrType) -> Option<Self> {
        let IrType::Named { module, name, args } = ty else {
            return None;
        };
        if module != STORAGE {
            return None;
        }
        let (owner, row) = match (name.as_str(), args.as_slice()) {
            ("Local", [region, row]) => {
                let IrType::Var(s) = &**region else {
                    return None;
                };
                (StorageOwner::Local(s.clone()), row)
            }
            ("Confined", [row]) => (StorageOwner::Confined, row),
            ("Exclusive", [row]) => (StorageOwner::Exclusive, row),
            ("Shared", [row]) => (StorageOwner::Shared, row),
            _ => return None,
        };
        let IrType::Record { fields, tail } = &**row else {
            return None;
        };
        Some(Self {
            owner,
            fields,
            tail: tail.as_deref(),
        })
    }

    pub fn slot(&self, label: &str) -> Option<(StorageFieldMode, &'a TypeRef)> {
        let position = self
            .fields
            .binary_search_by(|(name, _)| crate::cmp_utf16(name, label))
            .ok()?;
        Some(slot_type(&self.fields[position].1))
    }
}

fn slot_type(ty: &TypeRef) -> (StorageFieldMode, &TypeRef) {
    if let IrType::Named { module, name, args } = &**ty
        && module == STORAGE
        && let [value] = args.as_slice()
    {
        match name.as_str() {
            "MutableSlot" => return (StorageFieldMode::Mutable, value),
            "AtomicSlot" => return (StorageFieldMode::Atomic, value),
            "PublicationSlot" => return (StorageFieldMode::Publication, value),
            _ => {}
        }
    }
    (StorageFieldMode::Plain, ty)
}

/// Capabilities used by the official JS, Go, and VM backends with private storage objects.
pub const PRIVATE_STORAGE_CAPABILITIES: [&str; 5] = [
    "storage.local",
    "storage.confined",
    "storage.exclusive",
    "storage.borrow",
    "storage.atomic",
];
pub const STORAGE_CAPABILITY_VERSION: &str = "0.1.0";

impl crate::Module {
    /// Enumerate storage instructions in this module that are not supported on
    /// single-owner private storage handles (e.g. `Shared`, RMW atomics,
    /// `Publication`, `Transfer`).
    pub fn each_unsupported_private_storage(&self, mut f: impl FnMut(&'static str, crate::Span)) {
        fn walk(expr: &Expr, f: &mut dyn FnMut(&'static str, crate::Span)) {
            if let crate::ExprKind::Storage(storage) = &expr.kind {
                if !storage.op.is_private_operation() {
                    f(storage.op.capability(), expr.span);
                }
                if matches!(storage.op, StorageOp::Alloc { .. })
                    && let Some(layout) = expr.ty.as_deref().and_then(StorageLayout::from_type)
                {
                    for (_, ty) in layout.fields {
                        if slot_type(ty).0 == StorageFieldMode::Publication {
                            f("storage.publication", expr.span);
                        }
                    }
                }
            }
            expr.each_child(&mut |child| walk(child, f));
        }
        for item in &self.items {
            item.each_body(&mut |body| walk(body, &mut f));
        }
    }

    /// Enumerate instruction requirements and source locations from the actual IR.
    pub fn each_storage_requirement(&self, mut f: impl FnMut(&'static str, crate::Span)) {
        fn walk(expr: &Expr, f: &mut dyn FnMut(&'static str, crate::Span)) {
            if let crate::ExprKind::Storage(storage) = &expr.kind {
                f(storage.op.capability(), expr.span);
                if matches!(storage.op, StorageOp::Alloc { .. })
                    && let Some(layout) = expr.ty.as_deref().and_then(StorageLayout::from_type)
                {
                    for (_, ty) in layout.fields {
                        match slot_type(ty).0 {
                            StorageFieldMode::Atomic => f("storage.atomic", expr.span),
                            StorageFieldMode::Publication => f("storage.publication", expr.span),
                            StorageFieldMode::Plain | StorageFieldMode::Mutable => {}
                        }
                    }
                }
            }
            expr.each_child(&mut |child| walk(child, f));
        }
        for item in &self.items {
            item.each_body(&mut |body| walk(body, &mut f));
        }
    }
}

impl crate::Program {
    /// The storage capabilities of the modules the program runs: a built-in
    /// module it never reaches demands none. The host and request validation
    /// both count them so.
    pub fn storage_requirements(&self) -> BTreeSet<&'static str> {
        let mut names = BTreeSet::new();
        let reached = self.reached_modules();
        for (module, _) in self.modules.iter().zip(reached).filter(|(_, r)| *r) {
            module.each_storage_requirement(|name, _| {
                names.insert(name);
            });
        }
        names
    }

    /// Returns the first capability name in this program that is not supported
    /// on single-owner private storage handles (`Local`, `Confined`,
    /// `Exclusive`), checking both required capabilities and unsupported
    /// operations (such as `Shared` storage, atomic RMW/stores, `Publication`,
    /// or `Transfer`).
    pub fn unsupported_private_storage(&self) -> Option<&'static str> {
        if let Some(name) = self
            .storage_requirements()
            .into_iter()
            .find(|name| !PRIVATE_STORAGE_CAPABILITIES.contains(name))
        {
            return Some(name);
        }
        let mut unsupported = None;
        for module in &self.modules {
            module.each_unsupported_private_storage(|name, _| {
                unsupported.get_or_insert(name);
            });
        }
        unsupported
    }
}
