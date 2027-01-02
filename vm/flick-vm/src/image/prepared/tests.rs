//! The bytes of a prepared image: what comes back, what is refused and why.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::panic;

use flick_core::ir::memory::{self, HostServiceIntrinsic, Program};
use flick_vm_engine::opcode_meta::{ALL_KINDS, InstrKind};
use sha2::{Digest as _, Sha256};

use super::codec::{self, CodecError};
use super::layout::{BYTECODE_VERSION, HEADER_BYTES, seal};
use super::*;
use crate::image::tests_requirements::image_with_service;
use crate::image::{IMAGE_FORMS, format_hash};

type Names = &'static [&'static str];

thread_local! {
    static NAMES: RefCell<BTreeMap<&'static str, BTreeSet<Names>>> = const { RefCell::new(BTreeMap::new()) };
}

pub(super) fn note_names(of: &'static str, names: Names) {
    NAMES.with_borrow_mut(|all| all.entry(of).or_default().insert(names));
}

fn read_all<T: DeserializeOwned>(bytes: &[u8]) -> Result<T, CodecError> {
    codec::read(bytes, &mut MAX_VALUES.clone())
}

fn bytes_of<T: Serialize>(value: &T) -> Vec<u8> {
    let mut out = Vec::new();
    codec::write(value, &mut out).expect("a value that the format has");
    out
}

/// The kinds that every build has.
fn kinds() -> impl Iterator<Item = InstrKind> {
    let is_there = |kind: &InstrKind| !["NativeFfi", "Plugin"].contains(&&*format!("{kind:?}"));
    ALL_KINDS.iter().copied().filter(is_there)
}

fn image() -> PreparedImage {
    let image = image_with_service("make_adder", HostServiceIntrinsic::HttpClose);
    PreparedImage::build(&image).expect("prepared image")
}

#[test]
fn every_instruction_comes_back_and_no_part_of_one_is_one() {
    for kind in kinds() {
        for seed in 0..40 {
            let instr = kind.sample(seed);
            let bytes = bytes_of(&instr);
            let back: Instr = read_all(&bytes).unwrap_or_else(|err| panic!("{instr:?}: {err}"));
            assert_eq!(format!("{back:?}"), format!("{instr:?}"));
            assert_eq!(bytes_of(&back), bytes, "{instr:?}");
            for len in 0..bytes.len() {
                read_all::<Instr>(&bytes[..len]).expect_err("half an instruction");
            }
            let longer = [&*bytes, &[0]].concat();
            read_all::<Instr>(&longer).expect_err("an instruction and a byte");
        }
    }
}

fn hash_of_names() -> String {
    let names = |list: Names| {
        let known: Vec<_> = (list.iter())
            .filter(|name| !["NativeFfi", "Plugin"].contains(name))
            .collect();
        format!("{known:?}\n")
    };
    let mut hash = Sha256::new();
    NAMES.with_borrow(|all| {
        for (of, lists) in all {
            hash.update(of);
            for list in lists {
                hash.update(names(list));
            }
        }
    });
    format_hash(&hash.finalize().into())
}

/// Reads bytes at random, which comes to every type inside `T`.
fn read_any<T: DeserializeOwned>(seeds: Range<u64>) {
    for seed in seeds {
        let mut random = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
        let bytes: Vec<u8> = (0..128)
            .map(|at| {
                random ^= random << 13;
                random ^= random >> 7;
                random ^= random << 17;
                let [small, byte, ..] = random.to_be_bytes();
                // the first says which variant it is, the others mostly go on
                byte % if at == 0 || small % 4 == 0 { 128 } else { 4 }
            })
            .collect();
        // most of them are no value, and only what was asked for matters
        drop(read_all::<T>(&bytes));
    }
}

#[test]
fn another_form_of_an_image_has_another_hash() {
    let read = |seeds: Range<u64>| {
        read_any::<Program>(seeds.clone());
        read_any::<memory::Instruction>(seeds.clone());
        read_any::<memory::Operation>(seeds.clone());
        read_any::<memory::Intrinsic>(seeds.clone());
        read_any::<memory::ForeignCallSpec>(seeds);
        hash_of_names()
    };
    let hash = read(0..100_000);
    assert_eq!(
        read(100_000..200_000),
        hash,
        "it has not come to every type"
    );
    assert_eq!(hash, IMAGE_FORMS, "write the new hash there");
}

/// The numbers in the file stand for fields and variants, so another order of
/// them, or a new one, is another format.
#[test]
fn another_form_of_the_instructions_has_another_version() {
    PreparedImage::decode(&image().encode().expect("encode")).expect("decode");
    for kind in kinds() {
        read_all::<Instr>(&bytes_of(&kind.sample(1))).expect("a sample");
    }
    let hash = hash_of_names();
    let pinned = (
        2,
        "1b1579d921a8f851e9326866c2dd553eea132cb5282969df199044d8543d7a7e",
    );
    assert_eq!(
        (BYTECODE_VERSION, &*hash),
        pinned,
        "raise BYTECODE_VERSION and write the new pair here"
    );
}

#[test]
fn an_integer_has_one_form() {
    for x in [0, 1, 0x7f, 0x80, 0x3fff, 0x4000, u64::MAX - 1, u64::MAX] {
        assert_eq!(read_all::<u64>(&bytes_of(&x)), Ok(x));
    }
    for x in [0, -1, 1, 63, 64, -64, -65, i64::MAX, i64::MIN] {
        assert_eq!(read_all::<i64>(&bytes_of(&x)), Ok(x));
    }
    for longer in [&[0x80, 0][..], &[0xff, 0x80, 0]] {
        read_all::<u64>(longer).expect_err("zeros on top");
    }
    let mut past = [0xff; 10];
    past[9] = 2;
    read_all::<u64>(&past).expect_err("a bit past the 64th");
    past[9] = 0x81;
    read_all::<u64>(&past).expect_err("more than ten bytes");
    read_all::<u8>(&bytes_of(&256_u64)).expect_err("more than a byte has");
}

#[test]
fn floats_keep_every_bit() {
    for x in [0.0, -0.0, 1.5, f64::INFINITY, f64::MIN_POSITIVE, f64::NAN] {
        let back: f64 = read_all(&bytes_of(&x)).expect("a float");
        assert_eq!(back.to_bits(), x.to_bits());
    }
}

#[derive(Debug, PartialEq, Serialize, Deserialize)]
struct Record {
    always: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    sometimes: Option<u64>,
}

#[derive(Debug, PartialEq, Serialize, Deserialize)]
enum Tree {
    Leaf,
    Node(Box<Self>),
}

#[test]
fn values_that_are_not_the_type_are_refused() {
    let whole = Record {
        always: 7,
        sometimes: Some(8),
    };
    let part = Record {
        always: 7,
        sometimes: None,
    };
    assert_eq!(bytes_of(&whole), [0, 7, 1, 8]);
    assert_eq!(bytes_of(&part), [0b10, 7]);
    assert_eq!(read_all::<Record>(&[0, 7, 1, 8]), Ok(whole));
    assert_eq!(read_all::<Record>(&[0b10, 7]), Ok(part));
    for (bytes, why) in [
        (&[0b01, 1, 8][..], "missing field"),
        (&[0b110, 7], "a field that it does not have"),
        (&[0, 7, 2, 8], "neither yes nor no"),
    ] {
        let err = read_all::<Record>(bytes).expect_err("no record");
        assert!(err.to_string().contains(why), "{bytes:?}: {err}");
    }
    read_all::<Tree>(&[4]).expect_err("a variant that the type does not have");
    read_all::<Tree>(&[1, 1]).expect_err("a variant without a field");
    read_all::<String>(&[1, 0xff]).expect_err("text that is not UTF-8");
    read_all::<bool>(&[2]).expect_err("neither yes nor no");
}

#[test]
fn what_a_short_file_can_ask_for_has_a_limit() {
    let huge = bytes_of(&(u64::MAX >> 1));
    for err in [
        read_all::<Vec<u64>>(&huge).expect_err("a list without items"),
        read_all::<Vec<u64>>(&bytes_of(&(1_u64 << 40))).expect_err("a list without items"),
    ] {
        assert!(err.to_string().contains("end inside a value"), "{err}");
    }
    read_all::<String>(&huge).expect_err("text without bytes");
    let err = read_all::<Tree>(&vec![2; 100_000]).expect_err("a deep tree");
    assert!(err.to_string().contains("too deep"), "{err}");

    let list = bytes_of(&vec![0_u64; 10]);
    assert_eq!(codec::read(&list, &mut 11), Ok(vec![0_u64; 10]));
    let err = codec::read::<Vec<u64>>(&list, &mut 10).expect_err("no budget");
    assert!(err.to_string().contains("more values"), "{err}");
}

/// Every byte outside the sections has one right value.
#[test]
fn a_file_has_one_form() {
    let file = image().encode().expect("encode");
    let read = PreparedImage::decode(&file).expect("decode");
    assert_eq!(read.encode().expect("encode"), file);
    let sections = Sections::parse(&*file).expect("sections");
    let place = |section| {
        let bytes = sections.get(section).expect("a section");
        let start = bytes.as_ptr() as usize - file.as_ptr() as usize;
        start..start + bytes.len()
    };
    let first = place(Section::Manifest).start;
    for at in 0..first {
        for bit in 0..8 {
            let mut bad = file.clone();
            bad[at] ^= 1 << bit;
            if at >= HEADER_BYTES {
                seal(&mut bad);
            }
            assert!(
                PreparedImage::decode(&bad).is_err(),
                "bit {bit} of byte {at} says nothing"
            );
        }
    }
    for at in place(Section::Functions) {
        for bit in 0..8 {
            let mut bad = file.clone();
            bad[at] ^= 1 << bit;
            seal(&mut bad);
            PreparedImage::decode(&bad).expect_err("a function out of place");
        }
    }
    for at in first..file.len() {
        let mut bad = file.clone();
        bad[at] ^= 1;
        PreparedImage::decode(&bad).expect_err("a damaged byte");
    }
    for len in 0..file.len() {
        PreparedImage::decode(&file[..len]).expect_err("a part of the file");
    }
    for more in 1..=9 {
        let mut longer = file.clone();
        longer.resize(file.len() + more, 0);
        PreparedImage::decode(&longer).expect_err("the file and more");
    }
}

/// `edit` of the manifest or the tables, written as [`PreparedImage::encode`]
/// writes them.
fn edited(edit: impl FnOnce(&mut Manifest)) -> Result<Vec<u8>, ImageError> {
    let mut image = image();
    edit(&mut image.manifest);
    image.encode()
}

#[test]
fn a_manifest_cannot_hide_what_the_code_needs() {
    let whole = image();
    assert!(!whole.manifest.capabilities.is_empty());
    assert!(!whole.manifest.services.is_empty());
    for (edit, why) in [
        (
            (|manifest| manifest.capabilities.clear()) as fn(&mut Manifest),
            "that the manifest leaves out",
        ),
        (
            |manifest| manifest.services.clear(),
            "that the manifest leaves out",
        ),
        (
            |manifest| manifest.entry = Name::new("App", "tag"),
            "not the one of the manifest",
        ),
    ] {
        let err = edited(edit).expect_err("a false manifest");
        assert!(err.to_string().contains(why), "{err}");
    }
}

#[test]
fn an_ordinary_image_and_a_prepared_one_name_each_other() {
    let ordinary = image_with_service("make_adder", HostServiceIntrinsic::HttpClose);
    let err = PreparedImage::decode(&ordinary.encode().expect("encode")).expect_err("ordinary");
    assert!(err.to_string().contains("prepared image"), "{err}");
    let err = VmImage::decode(&image().encode().expect("encode")).expect_err("prepared");
    assert!(err.to_string().contains("prepared"), "{err}");
}
