use std::collections::BTreeMap;
use std::fmt::{self, Debug};

use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize, Serializer};

use super::read;

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
enum Shape {
    Empty,
    One(u32),
    Two(String, Option<Box<Shape>>),
    Named { left: i64, right: Vec<Shape> },
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
struct Unit;

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
struct Wrapped(f64);

/// Its fields are read through what serde keeps for a flattened struct.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
struct Inner {
    kind: Shape,
    count: i8,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(untagged)]
enum Either {
    Number(i64),
    Text(String),
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
struct Everything {
    shapes: Vec<Shape>,
    #[serde(flatten)]
    inner: Inner,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    absent: Option<u8>,
    unit: (),
    unit_struct: Unit,
    present: Option<bool>,
    naturals: (u8, u16, u32, u64),
    integers: (i8, i16, i32, i64),
    wide: (i128, i128, i128),
    floats: (f32, f64, Wrapped),
    letter: char,
    bytes: [u8; 4],
    by_number: BTreeMap<u32, String>,
    either: Vec<Either>,
    display: Parts,
}

/// Text that is written in parts, whose length nothing knows before.
#[derive(Debug, Clone, PartialEq, Deserialize)]
struct Parts(String);

impl Serialize for Parts {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        struct Each<'a>(&'a str);
        impl fmt::Display for Each<'_> {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                self.0.split_inclusive(' ').try_for_each(|x| f.write_str(x))
            }
        }
        s.collect_str(&Each(&self.0))
    }
}

fn write<T: Serialize>(value: &T) -> Vec<u8> {
    let mut bytes = Vec::new();
    ciborium::into_writer(value, &mut bytes).expect("the value serializes");
    bytes
}

fn everything() -> Everything {
    let two = Shape::Two("ключ".into(), Some(Box::new(Shape::Empty)));
    Everything {
        shapes: vec![
            Shape::Empty,
            Shape::One(70_000),
            Shape::Two(String::new(), None),
            Shape::Named {
                left: -1,
                right: vec![two.clone(), Shape::Empty],
            },
        ],
        inner: Inner {
            kind: two,
            count: -128,
        },
        absent: None,
        unit: (),
        unit_struct: Unit,
        present: Some(true),
        naturals: (u8::MAX, u16::MAX, u32::MAX, u64::MAX),
        integers: (i8::MIN, i16::MIN, i32::MIN, i64::MIN),
        wide: (i128::from(u64::MAX) + 1, -i128::from(u64::MAX) - 2, 7),
        floats: (0.1, 0.1, Wrapped(1.5)),
        letter: 'ж',
        bytes: [0, 1, 254, 255],
        by_number: [(3, "x".repeat(300)), (90_000, "b".into())].into(),
        either: vec![Either::Number(-5), Either::Text("a b".into())],
        display: Parts("one two three".into()),
    }
}

/// Reads the whole of `bytes`, as `ciborium` does.
fn same<T: DeserializeOwned + Debug>(bytes: &[u8]) -> Option<T> {
    let mut rest = bytes;
    let ours: Option<T> = read(&mut rest).ok();
    let mut theirs_rest = bytes;
    let theirs: Option<T> = ciborium::from_reader(&mut theirs_rest).ok();
    if let (Some(ours), Some(theirs)) = (&ours, &theirs) {
        // as text, in which a NaN is like another
        assert_eq!(format!("{ours:?}"), format!("{theirs:?}"), "{bytes:02x?}");
        assert_eq!(rest, theirs_rest, "{bytes:02x?}");
    }
    assert!(
        ours.is_none() || theirs.is_some(),
        "only read here: {bytes:02x?}"
    );
    ours
}

#[test]
fn reads_what_ciborium_writes() {
    let value = everything();
    assert_eq!(same::<Everything>(&write(&value)), Some(value));
}

#[test]
fn reads_each_float() {
    let halves = (0..=u16::MAX).map(|bits| {
        let [high, low] = bits.to_be_bytes();
        vec![0xf9, high, low]
    });
    let others = [
        f64::MIN_POSITIVE,
        f64::MAX,
        1e-300,
        0.1,
        -0.0,
        f64::INFINITY,
    ]
    .map(|x| write(&x));
    for bytes in halves.chain(others) {
        let ours: f64 = read(&mut &*bytes).expect("a float");
        let theirs: f64 = ciborium::from_reader(&*bytes).expect("a float");
        let is_same = ours.to_bits() == theirs.to_bits() || ours.is_nan() && theirs.is_nan();
        assert!(is_same, "{ours} and {theirs} of {bytes:02x?}");
    }
}

#[test]
fn stops_after_the_value() {
    let mut bytes = write(&(1, "a"));
    bytes.push(7);
    let mut rest = &*bytes;
    assert_eq!(read(&mut rest), Ok((1, "a".to_owned())));
    assert_eq!(rest, [7]);
}

#[test]
fn refuses_a_part_of_a_value() {
    let bytes = write(&everything());
    for len in 0..bytes.len() {
        assert!(read::<Everything>(&mut &bytes[..len]).is_err(), "{len}");
    }
}

/// A changed byte gives an error or what `ciborium` reads, and no panic.
#[test]
fn reads_damaged_values_as_ciborium_does() {
    let mut bytes = write(&everything());
    for at in 0..bytes.len() {
        let was = bytes[at];
        for change in 1..=u8::MAX {
            bytes[at] = was ^ change;
            same::<Everything>(&bytes);
        }
        bytes[at] = was;
    }
}

#[derive(Debug, Deserialize)]
struct Nest(#[allow(dead_code)] Vec<Nest>);

/// A struct that knows none of the fields it is given.
#[derive(Debug, Deserialize)]
struct Nothing {}

#[test]
fn bounds_the_nesting() {
    let nested = |depth: usize| [vec![0x81; depth], vec![0x80]].concat();
    assert!(same::<Nest>(&nested(255)).is_some());
    assert!(same::<Nest>(&nested(256)).is_none());
    let field = |depth: usize| [vec![0xa1, 0x61, b'x'], nested(depth)].concat();
    assert!(same::<Nothing>(&field(200)).is_some());
    assert!(same::<Nothing>(&field(100_000)).is_none());
}
