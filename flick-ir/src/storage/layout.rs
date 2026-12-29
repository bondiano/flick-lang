//! Storage handle layout decoding and local-region type substitution helpers.

use super::{STORAGE, StorageFieldMode, StorageOwner};
use crate::{IrType, TypeRef};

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

pub(crate) fn slot_type(ty: &TypeRef) -> (StorageFieldMode, &TypeRef) {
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
