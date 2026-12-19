use std::slice;
use std::sync::Arc;

use flick_core::ir::memory::{CField, CStructForm, CStructLayout};

use super::c_struct::{CLayout, resolve};
use super::{FlatHeap, FlatVal, MarshalOutState};
use crate::heap::{Data, Heap, Value};

fn tagged(tag: &str, fields: &[CField], earlier: &[CStructLayout]) -> CStructLayout {
    let in_order: Vec<(usize, CField)> = fields.iter().copied().enumerate().collect();
    CStructLayout::natural(CStructForm::Tagged { tag: tag.into() }, &in_order, earlier)
        .expect("layout")
}

fn layouts(table: &[CStructLayout]) -> Vec<Arc<CLayout>> {
    resolve(table)
}

const ALL: [CField; 11] = [
    CField::Bool,
    CField::Int8,
    CField::Int16,
    CField::Int32,
    CField::Int64,
    CField::UInt8,
    CField::UInt16,
    CField::UInt32,
    CField::UInt64,
    CField::Float32,
    CField::Float64,
];

#[test]
fn every_c_field_round_trips_through_its_little_endian_bytes() {
    let table = [tagged("T.All", &ALL, &[])];
    let resolved = layouts(&table);
    // a NaN whose bits collide with the value tags needs a boxed float
    let colliding = f64::from_bits(u64::MAX);
    assert!(FlatVal::try_from_float(colliding).is_none());
    for float in [-0.0, f64::MIN_POSITIVE / 2.0, colliding] {
        let mut flat = FlatHeap::new();
        let values = vec![
            FlatVal::from_bool(true),
            FlatVal::from_int8(i8::MIN),
            FlatVal::from_int16(i16::MAX),
            FlatVal::from_int(i32::MIN),
            flat.from_int64(i64::MIN),
            FlatVal::from_uint8(u8::MAX),
            FlatVal::from_uint16(u16::MAX),
            FlatVal::from_uint32(u32::MAX),
            flat.from_uint64(u64::MAX),
            FlatVal::from_float32(f32::from_bits(0x7FC0_1234)),
            flat.from_float(float),
        ];
        let object = flat
            .construct_c_struct(&resolved[0], values)
            .expect("construct");
        let data = flat.c_struct(object).expect("a C struct object");
        let fields = data.fields().expect("fields");
        assert_eq!(fields[0].as_bool(), Some(true));
        assert_eq!(fields[1].as_int8(), Some(i8::MIN));
        assert_eq!(fields[2].as_int16(), Some(i16::MAX));
        assert_eq!(fields[3].as_int(), Some(i32::MIN));
        assert_eq!(flat.as_int64(fields[4]).ok(), Some(i64::MIN));
        assert_eq!(fields[5].as_uint8(), Some(u8::MAX));
        assert_eq!(fields[6].as_uint16(), Some(u16::MAX));
        assert_eq!(fields[7].as_uint32(), Some(u32::MAX));
        assert_eq!(flat.as_uint64(fields[8]).ok(), Some(u64::MAX));
        assert_eq!(fields[9].as_float32().map(f32::to_bits), Some(0x7FC0_1234));
        assert_eq!(
            flat.as_float(fields[10]).ok().map(f64::to_bits),
            Some(float.to_bits())
        );

        // the bytes are the C layout: natural alignment, little endian
        let bytes = data.c_bytes();
        let at = |i: usize| table[0].fields[i].offset as usize;
        assert_eq!(bytes.len(), table[0].size as usize);
        assert_eq!(bytes[at(0)], 1);
        assert_eq!(bytes[at(1)], 0x80);
        assert_eq!(bytes[at(2)..at(2) + 2], i16::MAX.to_le_bytes());
        assert_eq!(bytes[at(3)..at(3) + 4], i32::MIN.to_le_bytes());
        assert_eq!(bytes[at(4)..at(4) + 8], i64::MIN.to_le_bytes());
        assert_eq!(bytes[at(8)..at(8) + 8], u64::MAX.to_le_bytes());
        assert_eq!(bytes[at(9)..at(9) + 4], 0x7FC0_1234_u32.to_le_bytes());
        assert_eq!(bytes[at(10)..at(10) + 8], float.to_bits().to_le_bytes());

        flat.drop_val(object).expect("drop");
        flat.finish()
            .expect("dropping the struct frees its boxed fields");
    }
}

#[test]
fn a_nested_struct_is_inline_and_reads_back_as_the_nested_value() {
    let inner = tagged("T.Inner", &[CField::Int16, CField::Float32], &[]);
    let table = [
        inner.clone(),
        tagged(
            "T.Outer",
            &[CField::Int8, CField::Struct(0), CField::Bool],
            slice::from_ref(&inner),
        ),
    ];
    let resolved = layouts(&table);
    let mut flat = FlatHeap::new();
    let nested = flat
        .construct_c_struct(
            &resolved[0],
            vec![FlatVal::from_int16(-2), FlatVal::from_float32(0.5)],
        )
        .expect("inner");
    let inner_bytes = flat.c_struct(nested).expect("inner").c_bytes();
    let outer = flat
        .construct_c_struct(
            &resolved[1],
            vec![FlatVal::from_int8(7), nested, FlatVal::from_bool(false)],
        )
        .expect("outer");
    let offset = table[1].fields[1].offset as usize;
    let bytes = flat.c_struct(outer).expect("outer").c_bytes();
    assert_eq!(bytes[offset..offset + inner_bytes.len()], inner_bytes[..]);
    let (tag, ord, len) = flat.tagged_info(outer).expect("tagged");
    assert_eq!((tag.as_str(), ord, len), ("T.Outer", 3, 3));
    let read = flat.project(outer, 1).expect("project");
    assert_eq!(read, nested, "the nested struct is the field's own object");
    flat.drop_val(read).expect("drop read");
    flat.drop_val(outer).expect("drop");
    flat.finish().expect("no leaks");
}

#[test]
fn export_gives_the_reference_cell_and_reuse_gives_a_null_token() {
    let table = [tagged("T.Pair", &[CField::Int32, CField::Float64], &[])];
    let resolved = layouts(&table);
    let mut flat = FlatHeap::new();
    let object = flat
        .construct_c_struct(
            &resolved[0],
            vec![
                FlatVal::from_int(3),
                FlatVal::try_from_float(-0.0).expect("float"),
            ],
        )
        .expect("construct");
    let mut heap = Heap::new();
    let mut state = MarshalOutState::default();
    let value = super::export_value(&flat, &mut heap, object, &mut state).expect("export");
    let Value::Object(token) = &value else {
        panic!("{value:?}")
    };
    match &heap.object(token.id).expect("exported").data {
        Data::Tagged {
            tag,
            ordinary_fields,
            fields,
            ..
        } => {
            assert_eq!((tag.as_str(), *ordinary_fields), ("T.Pair", 2));
            assert!(matches!(fields[0], Value::Int(3)));
            assert!(matches!(fields[1], Value::Float(f) if f.to_bits() == (-0.0f64).to_bits()));
        }
        other => panic!("{other:?}"),
    }
    heap.drop_value(value).expect("release");
    heap.finish().expect("reference heap empty");

    // a C struct is never recycled: its bytes are not Flick slots
    let token = flat.drop_reuse(object).expect("drop reuse");
    assert_eq!(token, FlatVal::REUSE_NULL);
    flat.finish().expect("the candidate is released");
}
