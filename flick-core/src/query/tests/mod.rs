//! A small language to ask about, so that every property of the graph has a
//! program that shows it. A file is one line:
//!
//! - `7`, a number;
//! - `+ a b`, the sum of other files;
//! - `? f a b`, the value of `a` when `f` is 0, else of `b`.
//!
//! A file that is absent or says anything else has the value 0.

mod replay;
mod settle;
mod threads;
mod traces;

use std::collections::BTreeMap;
use std::sync::Mutex;

use super::{Fingerprint, Gave, Graph, Kind, Providers, Query, Ran, Reads, Stopped, Values};

/// The files of one snapshot.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
struct Files(BTreeMap<String, String>);

impl Files {
    fn of(files: &[(&str, &str)]) -> Self {
        Self(
            files
                .iter()
                .map(|&(name, text)| (name.into(), text.into()))
                .collect(),
        )
    }

    fn with(&self, name: &str, text: &str) -> Self {
        let mut files = self.clone();
        files.0.insert(name.into(), text.into());
        files
    }

    fn without(&self, name: &str) -> Self {
        let mut files = self.clone();
        files.0.remove(name);
        files
    }
}

struct Text;

impl Query<Files> for Text {
    type Value = Option<String>;
    const NAME: &'static str = "text";
    const VERSION: u32 = 1;
    const KIND: Kind = Kind::Input;

    fn run(reads: &Reads<'_, Files>, key: &str) -> Result<Self::Value, Stopped> {
        Ok(reads.context.0.get(key).cloned())
    }

    fn fingerprint(value: &Self::Value) -> Option<Fingerprint> {
        Some(Fingerprint::of_parts(value.iter().map(String::as_bytes)))
    }
}

/// The words of a file: small, wanted by every run.
struct Words;

impl Query<Files> for Words {
    type Value = Vec<String>;
    const NAME: &'static str = "words";
    const VERSION: u32 = 1;
    const INLINE: bool = true;

    fn run(reads: &Reads<'_, Files>, key: &str) -> Result<Self::Value, Stopped> {
        let text = reads.get::<Text>(key)?;
        Ok((text.iter().flat_map(|text| text.split_whitespace()))
            .map(str::to_owned)
            .collect())
    }

    fn fingerprint(value: &Self::Value) -> Option<Fingerprint> {
        Some(Fingerprint::of_parts(value.iter().map(String::as_bytes)))
    }

    fn encode(value: &Self::Value) -> Option<Vec<u8>> {
        Some(value.join(" ").into_bytes())
    }

    fn decode(_: &Files, _: &str, bytes: Vec<u8>) -> Option<Self::Value> {
        let text = str::from_utf8(&bytes).ok()?;
        Some(text.split_whitespace().map(str::to_owned).collect())
    }
}

/// The number a file stands for.
struct Number;

impl Query<Files> for Number {
    type Value = i64;
    const NAME: &'static str = "number";
    const VERSION: u32 = 1;

    fn run(reads: &Reads<'_, Files>, key: &str) -> Result<i64, Stopped> {
        let words = reads.get::<Words>(key)?;
        let words: Vec<&str> = words.iter().map(String::as_str).collect();
        let number = |key: &str| reads.get::<Self>(key).map(|number| *number);
        match words[..] {
            ["+", ref files @ ..] => files.iter().map(|file| number(file)).sum(),
            ["?", flag, zero, other] => number(if number(flag)? == 0 { zero } else { other }),
            [written] => Ok(written.parse().unwrap_or(0)),
            _ => Ok(0),
        }
    }

    fn fingerprint(value: &i64) -> Option<Fingerprint> {
        Some(Fingerprint::of(&value.to_le_bytes()))
    }

    fn encode(value: &i64) -> Option<Vec<u8>> {
        Some(value.to_le_bytes().to_vec())
    }

    fn decode(_: &Files, _: &str, bytes: Vec<u8>) -> Option<i64> {
        bytes.try_into().ok().map(i64::from_le_bytes)
    }
}

/// Whether a number is odd: what often stays when the number changes.
struct Odd;

impl Query<Files> for Odd {
    type Value = bool;
    const NAME: &'static str = "odd";
    const VERSION: u32 = 1;

    fn run(reads: &Reads<'_, Files>, key: &str) -> Result<bool, Stopped> {
        Ok(*reads.get::<Number>(key)? % 2 != 0)
    }

    fn fingerprint(value: &bool) -> Option<Fingerprint> {
        Some(Fingerprint::of(&[u8::from(*value)]))
    }
}

/// A reader of [`Odd`] only.
struct Label;

impl Query<Files> for Label {
    type Value = String;
    const NAME: &'static str = "label";
    const VERSION: u32 = 1;

    fn run(reads: &Reads<'_, Files>, key: &str) -> Result<String, Stopped> {
        Ok(format!(
            "{key} is {}",
            if *reads.get::<Odd>(key)? {
                "odd"
            } else {
                "even"
            }
        ))
    }

    fn fingerprint(value: &String) -> Option<Fingerprint> {
        Some(Fingerprint::of(value.as_bytes()))
    }
}

fn providers() -> Providers<Files> {
    (Providers::new().with::<Text>().with::<Words>())
        .with::<Number>()
        .with::<Odd>()
        .with::<Label>()
}

/// Values in memory, as a host keeps them on disk.
#[derive(Default)]
struct Shelf(Mutex<BTreeMap<[u8; 32], Vec<u8>>>);

impl Values for Shelf {
    fn load(&self, id: &[u8; 32]) -> Option<Vec<u8>> {
        self.0.lock().expect("a shelf").get(id).cloned()
    }

    fn save(&self, bytes: &[u8]) -> Option<[u8; 32]> {
        let id = *blake3::hash(bytes).as_bytes();
        self.0.lock().expect("a shelf").insert(id, bytes.to_vec());
        Some(id)
    }
}

/// `query key` of each provider the last revision ran, inputs aside.
fn ran(graph: &Graph) -> Vec<String> {
    (graph.ran().iter())
        .filter(|ran| ran.query != Text::NAME && ran.gave != Gave::Returned)
        .map(|Ran { query, key, .. }| format!("{query} {key}"))
        .collect()
}

/// What `Q` of `key` is in `files`, in a new revision of `graph`.
fn asked<Q: Query<Files, Value: Clone>>(graph: &mut Graph, files: &Files, key: &str) -> Q::Value {
    let engine = graph.begin(providers());
    let value = engine.ask(files, None).get::<Q>(key).expect("an answer");
    Q::Value::clone(&value)
}
