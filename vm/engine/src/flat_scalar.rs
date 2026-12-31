//! Operators on numbers, and reads and slices of byte sequences, straight on
//! `FlatHeap` values: none copies an operand into a cold heap.

use std::cmp::Ordering;

use flick_core::ir::BinOp;
use flick_core::ir::memory::BytesIntrinsic;
use flick_core::numeric::{Num, int8_arith, int16_arith, uint8_arith, uint16_arith, uint32_arith};
use flick_vm_core::flat::{FlatHeap, FlatVal};
use flick_vm_core::{Error, FuelCounter};
use flick_vm_stdlib::primitives::{float_arith, float32_arith, slice_bytes};

use super::flat_hamt_hash::{alloc_option_none, alloc_option_some, flat_charge};

/// The result of an operator that needs no memory: on scalars, and a comparison
/// of strings, wide integers and constructors without fields. `None` for the
/// others.
pub(super) fn eval_scalar_binary(
    heap: &FlatHeap,
    op: BinOp,
    left: FlatVal,
    right: FlatVal,
) -> Option<FlatVal> {
    macro_rules! narrow {
        ($read:ident, $num:ident, $make:ident, $arith:ident) => {
            if let (Some(a), Some(b)) = (left.$read(), right.$read()) {
                return match op {
                    BinOp::Arith(arith, Num::$num) => Some(FlatVal::$make($arith(arith, a, b))),
                    _ => compared(op, Some(a.cmp(&b))),
                };
            }
        };
    }
    narrow!(as_uint8, UInt8, from_uint8, uint8_arith);
    narrow!(as_uint16, UInt16, from_uint16, uint16_arith);
    narrow!(as_uint32, UInt32, from_uint32, uint32_arith);
    narrow!(as_int8, Int8, from_int8, int8_arith);
    narrow!(as_int16, Int16, from_int16, int16_arith);
    if let (Some(a), Some(b)) = (left.as_float32(), right.as_float32()) {
        return match op {
            BinOp::Arith(arith, Num::Float32) => {
                Some(FlatVal::from_float32(float32_arith(arith, a, b)))
            }
            _ => compared(op, a.partial_cmp(&b)),
        };
    }
    if let (Ok(a), Ok(b)) = (heap.as_float(left), heap.as_float(right)) {
        return match op {
            BinOp::Arith(arith, Num::Float) => immediate_float(float_arith(arith, a, b)),
            _ => compared(op, a.partial_cmp(&b)),
        };
    }
    if !matches!(
        op,
        BinOp::Same | BinOp::NotSame | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
    ) {
        return None;
    }
    if let Some(order) = heap.object_order(left, right) {
        return compared(op, Some(order));
    }
    let (Ok((a, _, 0)), Ok((b, _, 0))) = (heap.tagged_info(left), heap.tagged_info(right)) else {
        return None;
    };
    match op {
        BinOp::Same => Some(FlatVal::from_bool(a == b)),
        BinOp::NotSame => Some(FlatVal::from_bool(a != b)),
        _ => None,
    }
}

/// The operators that order two scalars; no order is an operand that is `NaN`.
/// Structural equality is not among them, since it holds for two of those.
fn compared(op: BinOp, order: Option<Ordering>) -> Option<FlatVal> {
    let holds = match op {
        BinOp::Same => order == Some(Ordering::Equal),
        BinOp::NotSame => order != Some(Ordering::Equal),
        BinOp::Lt => order == Some(Ordering::Less),
        BinOp::Le => matches!(order, Some(Ordering::Less | Ordering::Equal)),
        BinOp::Gt => order == Some(Ordering::Greater),
        BinOp::Ge => matches!(order, Some(Ordering::Greater | Ordering::Equal)),
        _ => return None,
    };
    Some(FlatVal::from_bool(holds))
}

/// A computed float without an object. The sign of a computed `NaN` is
/// unspecified, and the negative ones are what a register cannot hold.
pub(super) fn immediate_float(value: f64) -> Option<FlatVal> {
    FlatVal::try_from_float(if value.is_nan() { f64::NAN } else { value })
}

/// The length of a byte sequence, the byte at an index and a slice.
pub(super) fn try_eval_bytes_flat(
    heap: &mut FlatHeap,
    op: BytesIntrinsic,
    args: &[FlatVal],
    fuel: &mut u64,
) -> Option<Result<FlatVal, Error>> {
    match op {
        BytesIntrinsic::Length => Some(bytes_length(heap, args[0], fuel)),
        BytesIntrinsic::Get => Some(bytes_get(heap, args[0], args[1], fuel)),
        BytesIntrinsic::At => Some(byte_at(heap, args[0], args[1], fuel).and_then(|byte| {
            byte.ok_or(Error::UnsupportedOperation("a byte outside its sequence"))
        })),
        BytesIntrinsic::Slice => Some(bytes_slice(heap, args[0], args[1], args[2], fuel)),
        _ => None,
    }
}

fn bytes_length(heap: &FlatHeap, bytes: FlatVal, fuel: &mut u64) -> Result<FlatVal, Error> {
    flat_charge(fuel, 1)?;
    let len = heap.bytes_len(bytes)?;
    Ok(FlatVal::from_int(i32::try_from(len).unwrap_or(i32::MAX)))
}

fn bytes_get(
    heap: &mut FlatHeap,
    index: FlatVal,
    bytes: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    match byte_at(heap, index, bytes, fuel)? {
        Some(byte) => alloc_option_some(heap, byte),
        None => alloc_option_none(heap),
    }
}

fn bytes_slice(
    heap: &mut FlatHeap,
    start: FlatVal,
    end: FlatVal,
    bytes: FlatVal,
    fuel: &mut u64,
) -> Result<FlatVal, Error> {
    flat_charge(fuel, 1)?;
    let (Some(start), Some(end)) = (start.as_int(), end.as_int()) else {
        return Err(Error::ExpectedInt);
    };
    let bytes = heap.shared_bytes(bytes)?;
    match slice_bytes(bytes, start, end, &mut FuelCounter(fuel))? {
        Some(part) => {
            let part = heap.alloc_bytes(part);
            alloc_option_some(heap, part)
        }
        None => alloc_option_none(heap),
    }
}

fn byte_at(
    heap: &FlatHeap,
    index: FlatVal,
    bytes: FlatVal,
    fuel: &mut u64,
) -> Result<Option<FlatVal>, Error> {
    flat_charge(fuel, 1)?;
    let index = index.as_int().ok_or(Error::ExpectedInt)?;
    let bytes = heap.bytes_slice(bytes)?;
    let byte = usize::try_from(index).ok().and_then(|at| bytes.get(at));
    Ok(byte.map(|&byte| FlatVal::from_int(i32::from(byte))))
}

#[cfg(test)]
mod tests {
    use flick_core::numeric::Arith;

    use super::*;

    fn holds(op: BinOp, a: FlatVal, b: FlatVal) -> Option<bool> {
        eval_scalar_binary(&FlatHeap::new(), op, a, b).and_then(FlatVal::as_bool)
    }

    #[test]
    fn narrow_numbers_wrap_and_compare_in_their_own_range() {
        let heap = FlatHeap::new();
        let (a, b) = (FlatVal::from_uint8(250), FlatVal::from_uint8(10));
        let sum = eval_scalar_binary(&heap, BinOp::Arith(Arith::Add, Num::UInt8), a, b);
        assert_eq!(sum.and_then(FlatVal::as_uint8), Some(4));
        assert_eq!(holds(BinOp::Gt, a, b), Some(true));
        assert_eq!(
            holds(BinOp::Lt, FlatVal::from_int8(-1), FlatVal::from_int8(1)),
            Some(true)
        );
        // mixed operands are no scalar operation
        assert_eq!(holds(BinOp::Lt, a, FlatVal::from_int8(1)), None);
    }

    #[test]
    fn a_computed_nan_stays_a_register_value() {
        let heap = FlatHeap::new();
        let zero = FlatVal::try_from_float(0.0).expect("zero");
        let nan = eval_scalar_binary(&heap, BinOp::Arith(Arith::Div, Num::Float), zero, zero)
            .expect("0 / 0");
        assert!(nan.as_unboxed_float().is_some_and(f64::is_nan));
        assert_eq!(holds(BinOp::Same, nan, nan), Some(false));
        assert_eq!(holds(BinOp::NotSame, nan, zero), Some(true));
        assert_eq!(holds(BinOp::Le, nan, zero), Some(false));
    }
}
