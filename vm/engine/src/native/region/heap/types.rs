//! The types of the functions that every module has.

use wasm_encoder::{TypeSection, ValType};

pub(super) const TY_FIELD_SLOT: u32 = 0;
/// From one number to another: `alloc` and most imports.
pub(super) const TY_NUMBER: u32 = 1;
pub(super) const TY_APPLY: u32 = 2;
pub(super) const TY_RESET: u32 = 3;
pub(super) const TY_RELEASE: u32 = 4;
pub(super) const TY_EMPTY: u32 = 5;
pub(super) const TY_REUSE: u32 = 6;
pub(super) const TY_UNIQUE: u32 = 7;
pub(super) const TY_TEXT: u32 = 8;
pub(super) const TY_ORDER: u32 = 9;
pub(super) const TY_STRING: u32 = 10;
pub(super) const TY_NUMBER_OP: u32 = 11;
pub(super) const TY_WIDE: u32 = 12;
pub(super) const TY_ITEM: u32 = 13;
pub(super) const TY_SPLIT: u32 = 14;
pub(super) const TY_PUT: u32 = 15;
pub(super) const TY_PICK: u32 = 16;
pub(super) const TY_SORT: u32 = 17;
pub(super) const TY_SETTLE: u32 = 18;
pub(super) const TY_LITERAL: u32 = 19;
pub(super) const TYPES: u32 = 20;

/// The types whose indices are constants.
pub(super) fn fixed() -> TypeSection {
    let mut types = TypeSection::new();
    types
        .ty()
        .function([ValType::I32, ValType::I32], [ValType::I32]);
    types.ty().function([ValType::I32], [ValType::I32]);
    types
        .ty()
        .function([ValType::I64, ValType::I64], [ValType::I64]);
    types.ty().function(
        [
            ValType::I32,
            ValType::I32,
            ValType::I64,
            ValType::I32,
            ValType::I32,
        ],
        [],
    );
    types.ty().function([ValType::I32], []);
    types.ty().function([ValType::I64], [ValType::I64]);
    types
        .ty()
        .function([ValType::I64, ValType::I32], [ValType::I32]);
    types.ty().function([ValType::I64], [ValType::I32]);
    types
        .ty()
        .function([ValType::I32, ValType::I64, ValType::I64], [ValType::I32]);
    types
        .ty()
        .function([ValType::I64, ValType::I64], [ValType::I32]);
    types.ty().function([ValType::I32], [ValType::I64]);
    types
        .ty()
        .function([ValType::I32, ValType::I64, ValType::I64], [ValType::I64]);
    types
        .ty()
        .function([ValType::I64, ValType::I32], [ValType::I64]);
    types.ty().function([ValType::I32; 3], [ValType::I64]);
    types.ty().function([ValType::I64, ValType::I32], []);
    types
        .ty()
        .function([ValType::I64, ValType::I32, ValType::I64], [ValType::I64]);
    types
        .ty()
        .function([ValType::I64, ValType::I32, ValType::I32], [ValType::I64]);
    types.ty().function(
        [
            ValType::I64,
            ValType::I64,
            ValType::I64,
            ValType::I32,
            ValType::I32,
        ],
        [ValType::I64],
    );
    types
        .ty()
        .function([ValType::I32, ValType::I64], [ValType::I64]);
    types.ty().function(
        [ValType::I32, ValType::I64, ValType::I64],
        [ValType::I64, ValType::I64],
    );
    types
}
