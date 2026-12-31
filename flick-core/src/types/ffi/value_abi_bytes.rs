//! The part of the value-ABI check for elements a host reaches in place.

use super::loan::RANGE_MODULE;
use super::value_abi::AbiCheck;
use super::value_abi_spec::AbiDirection;
use crate::types::lang::Lang;
use crate::types::ty::Type;

impl AbiCheck<'_, '_> {
    /// A range, a writer or a lease, whose elements a host reaches in place
    /// when they are bytes and the table has an entry for it.
    pub(super) fn check_bytes(
        &mut self,
        ty: &Type,
        module: &str,
        name: &str,
        args: &[&Type],
        direction: AbiDirection,
        depth: usize,
    ) -> bool {
        let key = match (module, name) {
            (RANGE_MODULE, "Range") => "range",
            (RANGE_MODULE, "Writer") => "writer",
            ("BufferPool", "Lease") => "lease",
            _ => return false,
        };
        let of_bytes = args
            .last()
            .is_some_and(|element| self.checker.whnf_captured(element).0.is_lang(Lang::UInt8));
        let entry = self.table.entry(key);
        // any other lease is a handle like every foreign type
        let known = entry.is_some() || self.table.unsupported_reason(key).is_some();
        if key == "lease" && !(of_bytes && known) {
            return false;
        }
        let reason = if entry.is_none() {
            self.table.refusal_reason(key).to_owned()
        } else if !of_bytes {
            "only elements of type `UInt8` are bytes in place; pass a copy of the others".to_owned()
        } else if direction != AbiDirection::In || depth > 0 {
            "bytes in place are a parameter of their own, not part of another value or a result"
                .to_owned()
        } else {
            return true;
        };
        self.refuse(ty, direction, &reason);
        true
    }
}
