//! Primitive hashing, equality, fuel charging, and collection-wrapper helpers
//! for native `FlatHeap` HAMT execution.

use flick_core::ir::BinOp;
use flick_vm_core::Error;
use flick_vm_core::accounting::Unmetered;
use flick_vm_core::bigint_norm::{bigint_text, normalize_bigint};
use flick_vm_core::flat::cold::ColdObject;
use flick_vm_core::flat::layout::{
    OBJ_BIGINT, OBJ_BOXED_F64, OBJ_COLD, OBJ_FLAG_COLD_PAYLOAD, OBJ_I64, OBJ_STRING, OBJ_TAGGED,
    OBJ_U64, OBJ_UTF16, SMALL_FLOAT32, SMALL_INT8, SMALL_INT16, SMALL_UINT8, SMALL_UINT16,
    SMALL_UINT32, word0_flags, word0_kind, word1_aux_id, word1_meta,
};
use flick_vm_core::flat::{
    FlatHeap, FlatVal, TAG_LIST, TAG_NONE, TAG_SOME, TAG_TUPLE, TagId, intern_tag,
};
use flick_vm_stdlib::primitives::binary_metered;

pub(super) const MAP_TAG_NAME: &str = "HashMap.HashMap.$Map";
pub(super) const SET_TAG_NAME: &str = "HashSet.HashSet.$Set";
const PRIM_HASH_DICT_KEY: &str = "$prim_hash";

#[inline]
pub(super) fn unsupported(reason: &str) -> Error {
    Error::UnsupportedPrimitive(reason.to_owned())
}

#[inline]
pub(super) fn flat_charge(fuel: &mut u64, work: usize) -> Result<(), Error> {
    let amount = u64::try_from(work).map_err(|_| Error::OutOfFuel)?;
    *fuel = fuel.checked_sub(amount).ok_or(Error::OutOfFuel)?;
    Ok(())
}

#[inline]
pub(super) const fn to_u32(hash: i32) -> u32 {
    u32::from_ne_bytes(hash.to_ne_bytes())
}

#[inline]
pub(super) const fn to_i32(hash: u32) -> i32 {
    i32::from_ne_bytes(hash.to_ne_bytes())
}

#[inline]
pub(super) const fn signed(value: u32) -> i32 {
    i32::from_ne_bytes(value.to_ne_bytes())
}

#[inline]
pub(super) const fn unsigned(value: i32) -> u32 {
    u32::from_ne_bytes(value.to_ne_bytes())
}

#[inline]
const fn optimize(value: u32) -> u32 {
    (value & 0xbfff_ffff) | ((value >> 1) & 0x4000_0000)
}

#[inline]
const fn mix(value: u32) -> u32 {
    let mut value = value ^ (value >> 16);
    value = value.wrapping_mul(0x85eb_ca6b);
    value ^= value >> 13;
    value = value.wrapping_mul(0xc2b2_ae35);
    value ^ (value >> 16)
}

#[inline]
const fn combine(left: u32, right: u32) -> u32 {
    mix(left
        .wrapping_mul(0x9e37_79b1)
        .wrapping_add(right.wrapping_mul(0x85eb_ca6b)))
}

fn hash_string(text: &str, fuel: &mut u64) -> Result<u32, Error> {
    flat_charge(fuel, text.len())?;
    if text.is_ascii() {
        let mut hash = 5381_u32;
        for &b in text.as_bytes().iter().rev() {
            flat_charge(fuel, 1)?;
            hash = hash.wrapping_mul(33) ^ u32::from(b);
        }
        return Ok(optimize(hash));
    }
    let units: Vec<u16> = text.encode_utf16().collect();
    hash_utf16(&units, fuel)
}

fn hash_utf16(units: &[u16], fuel: &mut u64) -> Result<u32, Error> {
    let mut hash = 5381_u32;
    for &unit in units.iter().rev() {
        flat_charge(fuel, 1)?;
        hash = hash.wrapping_mul(33) ^ u32::from(unit);
    }
    Ok(optimize(hash))
}

fn hash_number(value: f64) -> i32 {
    if let Ok(integer) = value.to_string().parse::<i32>() {
        return signed(optimize(unsigned(integer)));
    }
    let bits = if value.is_nan() {
        0x7ff8_0000_0000_0000
    } else {
        value.to_bits()
    };
    let bytes = bits.to_be_bytes();
    let high = u32::from_be_bytes(bytes[..4].try_into().expect("high word"));
    let low = u32::from_be_bytes(bytes[4..].try_into().expect("low word"));
    signed(optimize(combine(high, low)))
}

fn native_tag(id: &str) -> String {
    let hash = id.bytes().fold(0xcbf2_9ce4_8422_2325_u64, |hash, byte| {
        (hash ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3)
    });
    format!(
        "{}#{:012x}",
        id.rsplit('.').next().expect("constructor name"),
        hash >> 16
    )
}

pub(super) fn flat_hash(heap: &FlatHeap, val: FlatVal, fuel: &mut u64) -> Result<i32, Error> {
    flat_charge(fuel, 1)?;
    if let Some(i) = val.as_int() {
        return Ok(signed(optimize(unsigned(i))));
    }
    if let Some(f) = val.as_unboxed_float() {
        return Ok(hash_number(f));
    }
    if let Some(b) = val.as_bool() {
        let s = if b { "true" } else { "false" };
        return Ok(signed(optimize(mix(hash_string(s, fuel)?))));
    }
    if val.is_unit() {
        return Ok(signed(optimize(mix(hash_string("undefined", fuel)?))));
    }
    if let Some((subtag, payload)) = val.small_num_kind() {
        return Ok(match subtag {
            SMALL_INT8 => signed(optimize(unsigned(i32::from((payload & 0xFF) as i8)))),
            SMALL_INT16 => signed(optimize(unsigned(i32::from((payload & 0xFFFF) as i16)))),
            SMALL_UINT8 => signed(optimize(unsigned(i32::from((payload & 0xFF) as u8)))),
            SMALL_UINT16 => signed(optimize(unsigned(i32::from((payload & 0xFFFF) as u16)))),
            SMALL_UINT32 => hash_number(f64::from(payload)),
            SMALL_FLOAT32 => hash_number(f64::from(f32::from_bits(payload))),
            _ => return Err(unsupported("primitive hash of a capability")),
        });
    }
    if let Some(tid) = val.as_nominal_tag_id() {
        let name = TagId::from_raw(tid).as_str();
        if !matches!(
            name,
            "Prelude.Ordering.LT" | "Prelude.Ordering.EQ" | "Prelude.Ordering.GT"
        ) {
            return Err(unsupported("primitive hash of non-primitive nominal data"));
        }
        let ntag = native_tag(name);
        let result = 0x3001 ^ combine(hash_string("_tag", fuel)?, hash_string(&ntag, fuel)?);
        return Ok(signed(optimize(result)));
    }
    let Ok(ptr) = heap.check_ptr(val) else {
        return Err(unsupported("primitive hash of a capability"));
    };
    let w0 = heap.word0(ptr);
    let w1 = heap.word1(ptr);
    match word0_kind(w0) {
        OBJ_I64 => {
            let n = w1.cast_signed();
            Ok(signed(hash_string(&n.to_string(), fuel)?))
        }
        OBJ_U64 => Ok(signed(hash_string(&w1.to_string(), fuel)?)),
        OBJ_BOXED_F64 => Ok(hash_number(f64::from_bits(w1))),
        OBJ_STRING => {
            let Some(ColdObject::String { text, .. }) = heap.cold_get(word1_aux_id(w1)) else {
                return Err(Error::ExpectedString);
            };
            Ok(signed(hash_string(text, fuel)?))
        }
        OBJ_UTF16 => {
            let Some(ColdObject::Utf16(units)) = heap.cold_get(word1_aux_id(w1)) else {
                return Err(Error::ExpectedString);
            };
            Ok(signed(hash_utf16(units, fuel)?))
        }
        OBJ_BIGINT => {
            let Some(ColdObject::BigInt(text)) = heap.cold_get(word1_aux_id(w1)) else {
                return Err(Error::ExpectedBigInt);
            };
            let decimal = normalize_bigint(text, |work| flat_charge(fuel, work))?;
            Ok(signed(hash_string(&decimal, fuel)?))
        }
        OBJ_TAGGED => {
            if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) == 0 {
                let tag = TagId::from_raw(word1_aux_id(w1)).as_str();
                if word1_meta(w1) == 0
                    && matches!(
                        tag,
                        "Prelude.Ordering.LT" | "Prelude.Ordering.EQ" | "Prelude.Ordering.GT"
                    )
                {
                    let ntag = native_tag(tag);
                    let result =
                        0x3001 ^ combine(hash_string("_tag", fuel)?, hash_string(&ntag, fuel)?);
                    return Ok(signed(optimize(result)));
                }
            }
            Err(unsupported("primitive hash of non-primitive nominal data"))
        }
        OBJ_COLD => match heap.cold_get(word1_aux_id(w1)) {
            Some(ColdObject::Utf16(units)) => Ok(signed(hash_utf16(units, fuel)?)),
            _ => Err(unsupported(
                "primitive hash of executable/opaque or structural storage",
            )),
        },
        _ => Err(unsupported(
            "primitive hash of executable/opaque or structural storage",
        )),
    }
}

#[expect(
    clippy::float_cmp,
    reason = "Flick structural/SameValueZero equality compares exact bit equality except NaN/+0/-0"
)]
pub(super) fn flat_equal(heap: &mut FlatHeap, a: FlatVal, b: FlatVal) -> Result<bool, Error> {
    if let (Ok(fa), Ok(fb)) = (heap.as_float(a), heap.as_float(b)) {
        return Ok(fa == fb || (fa.is_nan() && fb.is_nan()));
    }
    if let (Some(fa), Some(fb)) = (a.as_float32(), b.as_float32()) {
        return Ok(fa == fb || (fa.is_nan() && fb.is_nan()));
    }
    if !a.is_ptr() && !b.is_ptr() {
        return Ok(a.raw() == b.raw());
    }
    if a.is_ptr() != b.is_ptr() {
        return Ok(false);
    }
    let pa = heap.check_ptr(a)?;
    let pb = heap.check_ptr(b)?;
    if pa == pb {
        return Ok(true);
    }
    let wa0 = heap.word0(pa);
    let wb0 = heap.word0(pb);
    let ka = word0_kind(wa0);
    let kb = word0_kind(wb0);
    if ka != kb {
        return fallback_equal_cold(heap, a, b);
    }
    let wa1 = heap.word1(pa);
    let wb1 = heap.word1(pb);
    match ka {
        OBJ_I64 | OBJ_U64 => Ok(wa1 == wb1),
        OBJ_BOXED_F64 => {
            let fa = f64::from_bits(wa1);
            let fb = f64::from_bits(wb1);
            Ok(fa == fb || (fa.is_nan() && fb.is_nan()))
        }
        OBJ_STRING => {
            let Some(ColdObject::String { text: sa, .. }) = heap.cold_get(word1_aux_id(wa1)) else {
                return Err(Error::ExpectedString);
            };
            let Some(ColdObject::String { text: sb, .. }) = heap.cold_get(word1_aux_id(wb1)) else {
                return Err(Error::ExpectedString);
            };
            Ok(sa == sb)
        }
        OBJ_UTF16 => {
            let Some(ColdObject::Utf16(ua)) = heap.cold_get(word1_aux_id(wa1)) else {
                return Err(Error::ExpectedString);
            };
            let Some(ColdObject::Utf16(ub)) = heap.cold_get(word1_aux_id(wb1)) else {
                return Err(Error::ExpectedString);
            };
            Ok(ua == ub)
        }
        OBJ_BIGINT => {
            let Some(ColdObject::BigInt(ba)) = heap.cold_get(word1_aux_id(wa1)) else {
                return Err(Error::ExpectedBigInt);
            };
            let Some(ColdObject::BigInt(bb)) = heap.cold_get(word1_aux_id(wb1)) else {
                return Err(Error::ExpectedBigInt);
            };
            Ok(bigint_text(ba)? == bigint_text(bb)?)
        }
        OBJ_TAGGED
            if (word0_flags(wa0) & OBJ_FLAG_COLD_PAYLOAD) == 0
                && (word0_flags(wb0) & OBJ_FLAG_COLD_PAYLOAD) == 0
                && word1_meta(wa1) == 0
                && word1_meta(wb1) == 0 =>
        {
            Ok(word1_aux_id(wa1) == word1_aux_id(wb1))
        }
        _ => fallback_equal_cold(heap, a, b),
    }
}

pub(super) fn fallback_equal_cold(
    heap: &mut FlatHeap,
    a: FlatVal,
    b: FlatVal,
) -> Result<bool, Error> {
    let out = super::flat_cold_boundary::flat_eval_cold_to_val(heap, &[a, b], |cold, args| {
        binary_metered(cold, BinOp::Eq, &args[0], &args[1], &mut Unmetered)
    })?;
    Ok(out.as_bool().unwrap_or(false))
}

pub(super) fn is_prim_dict(heap: &FlatHeap, dict: FlatVal) -> bool {
    let Ok(ptr) = heap.check_ptr(dict) else {
        return false;
    };
    let Some(ColdObject::Dictionary { entries }) = heap.cold_get(word1_aux_id(heap.word1(ptr)))
    else {
        return false;
    };
    entries
        .iter()
        .any(|(label, _)| label.as_str() == PRIM_HASH_DICT_KEY)
}

pub(super) fn extract_collection(
    heap: &FlatHeap,
    val: FlatVal,
) -> Result<(TagId, &'static str, FlatVal, FlatVal, i32), Error> {
    let (tag, fields) = heap
        .tagged_slice_fields(val)
        .map_err(|_| unsupported("expected HashMap or HashSet"))?;
    let canonical = match tag.as_str() {
        MAP_TAG_NAME => MAP_TAG_NAME,
        SET_TAG_NAME => SET_TAG_NAME,
        _ => return Err(unsupported("expected HashMap or HashSet")),
    };
    let size = fields[2]
        .as_int()
        .ok_or_else(|| unsupported("expected Int collection size"))?;
    Ok((tag, canonical, fields[0], fields[1], size))
}

pub(super) fn extract_root_rep(heap: &FlatHeap, val: FlatVal) -> Result<FlatVal, Error> {
    if val.is_unit() {
        return Ok(FlatVal::UNIT);
    }
    if heap.is_hamt_leaf(val)? || heap.is_hamt_branch(val)? {
        return Ok(val);
    }
    let (tag, fields) = heap
        .tagged_slice_fields(val)
        .map_err(|_| unsupported("expected HAMT root or collection"))?;
    if matches!(tag.as_str(), MAP_TAG_NAME | SET_TAG_NAME) {
        return Ok(fields[1]);
    }
    Err(unsupported("expected HAMT root or collection"))
}

pub(super) fn slice_vals(heap: &FlatHeap, list: FlatVal) -> Result<Vec<FlatVal>, Error> {
    let (backing_id, offset, len) = heap.list_view(list)?;
    let ptr = backing_id.word_idx;
    let w0 = heap.word0(ptr);
    if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) == 0 {
        let mut out = Vec::with_capacity(len);
        for i in offset..offset + len {
            out.push(heap.slot(ptr, i));
        }
        Ok(out)
    } else {
        let Some(ColdObject::LargeTagged { fields, .. }) =
            heap.cold_get(word1_aux_id(heap.word1(ptr)))
        else {
            return Err(Error::PatternKind("list"));
        };
        Ok(fields[offset..offset + len].to_vec())
    }
}

pub(super) fn read_tuple_2(heap: &FlatHeap, val: FlatVal) -> Result<(FlatVal, FlatVal), Error> {
    let ptr = heap.check_ptr(val)?;
    let w0 = heap.word0(ptr);
    if word0_kind(w0) != OBJ_TAGGED {
        return Err(Error::ExpectedObject);
    }
    let w1 = heap.word1(ptr);
    if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) == 0 {
        Ok((heap.slot(ptr, 0), heap.slot(ptr, 1)))
    } else if let Some(ColdObject::LargeTagged { fields, .. }) = heap.cold_get(word1_aux_id(w1)) {
        Ok((fields[0], fields[1]))
    } else {
        Err(Error::ExpectedObject)
    }
}

pub(super) fn read_tuple_3(
    heap: &FlatHeap,
    val: FlatVal,
) -> Result<(FlatVal, FlatVal, FlatVal), Error> {
    let ptr = heap.check_ptr(val)?;
    let w0 = heap.word0(ptr);
    if word0_kind(w0) != OBJ_TAGGED {
        return Err(Error::ExpectedObject);
    }
    let w1 = heap.word1(ptr);
    if (word0_flags(w0) & OBJ_FLAG_COLD_PAYLOAD) == 0 {
        Ok((heap.slot(ptr, 0), heap.slot(ptr, 1), heap.slot(ptr, 2)))
    } else if let Some(ColdObject::LargeTagged { fields, .. }) = heap.cold_get(word1_aux_id(w1)) {
        Ok((fields[0], fields[1], fields[2]))
    } else {
        Err(Error::ExpectedObject)
    }
}

pub(super) fn alloc_tagged_checked(
    heap: &mut FlatHeap,
    tag: TagId,
    fields: &[FlatVal],
) -> Result<FlatVal, Error> {
    let out = heap.construct_tagged(tag, fields.len(), fields);
    if let Err(err) = heap.check_byte_limit() {
        let _ = heap.drop_val(out);
        return Err(err);
    }
    Ok(out)
}

pub(super) fn alloc_option_some(heap: &mut FlatHeap, val: FlatVal) -> Result<FlatVal, Error> {
    alloc_tagged_checked(heap, TAG_SOME, &[val])
}

pub(super) fn alloc_option_none(heap: &mut FlatHeap) -> Result<FlatVal, Error> {
    alloc_tagged_checked(heap, TAG_NONE, &[])
}

pub(super) fn alloc_tuple(heap: &mut FlatHeap, fields: &[FlatVal]) -> Result<FlatVal, Error> {
    alloc_tagged_checked(heap, TAG_TUPLE, fields)
}

pub(super) fn alloc_list(heap: &mut FlatHeap, fields: &[FlatVal]) -> Result<FlatVal, Error> {
    alloc_tagged_checked(heap, TAG_LIST, fields)
}

pub(super) fn wrap_collection(
    heap: &mut FlatHeap,
    tag_name: &str,
    witness: FlatVal,
    root: FlatVal,
    size: i32,
) -> Result<FlatVal, Error> {
    let owned_witness = match heap.dup(witness) {
        Ok(w) => w,
        Err(err) => {
            let _ = heap.drop_val(root);
            return Err(err);
        }
    };
    alloc_tagged_checked(
        heap,
        intern_tag(tag_name),
        &[owned_witness, root, FlatVal::from_int(size)],
    )
}
