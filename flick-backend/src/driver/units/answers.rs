//! The bytes an answer is kept as. Its byte lists follow the rest of it as
//! they are: as numbers of a list they would take twice the room.

use std::mem;

use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};

use super::offers::Reads;
use crate::BuildResult;
use crate::units::{Conclusion, EmissionPlan, EmittedUnit, Remainder};

pub(super) trait Answer: Sized {
    fn encode(&self) -> Vec<u8>;
    /// `None` for bytes [`Self::encode`] never gives.
    fn decode(bytes: Vec<u8>) -> Option<Self>;
}

/// An emitted unit with the offers it depends on.
#[derive(Clone, Serialize, Deserialize)]
pub(super) struct Traced {
    pub reads: Reads,
    pub unit: EmittedUnit,
}

/// A record whose byte lists are kept apart.
trait Payloads: Clone + Serialize + DeserializeOwned {
    fn payloads(&mut self) -> Vec<&mut Vec<u8>>;
}

impl Payloads for EmissionPlan {
    fn payloads(&mut self) -> Vec<&mut Vec<u8>> {
        let facts = self.units.iter_mut().map(|unit| &mut unit.facts);
        let rest = match &mut self.rest {
            Remainder::Known(result) => result.payloads(),
            Remainder::Closing(facts) => vec![facts],
        };
        facts.chain(rest).collect()
    }
}

impl Payloads for BuildResult {
    fn payloads(&mut self) -> Vec<&mut Vec<u8>> {
        self.artifacts.iter_mut().map(|a| &mut a.bytes).collect()
    }
}

impl Payloads for Conclusion {
    fn payloads(&mut self) -> Vec<&mut Vec<u8>> {
        match self {
            Self::Finished(result) => result.payloads(),
            Self::More(plan) => plan.payloads(),
        }
    }
}

impl Payloads for Traced {
    fn payloads(&mut self) -> Vec<&mut Vec<u8>> {
        let artifacts = self.unit.artifacts.iter_mut().map(|a| &mut a.bytes);
        artifacts.chain([&mut self.unit.report]).collect()
    }
}

impl<T: Payloads> Answer for T {
    fn encode(&self) -> Vec<u8> {
        let mut record = self.clone();
        let payloads: Vec<_> = record.payloads().into_iter().map(mem::take).collect();
        let lengths: Vec<_> = payloads.iter().map(Vec::len).collect();
        let mut out = Vec::new();
        ciborium::into_writer(&(record, lengths), &mut out).expect("a plain record encodes");
        for payload in payloads {
            out.extend(payload);
        }
        out
    }

    fn decode(bytes: Vec<u8>) -> Option<Self> {
        let mut bytes = &bytes[..];
        let (mut record, lengths): (T, Vec<usize>) = ciborium::from_reader(&mut bytes).ok()?;
        let payloads = record.payloads();
        if payloads.len() != lengths.len() {
            return None;
        }
        for (payload, length) in payloads.into_iter().zip(lengths) {
            let (head, tail) = bytes.split_at_checked(length)?;
            *payload = head.to_vec();
            bytes = tail;
        }
        bytes.is_empty().then_some(record)
    }
}

#[cfg(test)]
mod tests {
    use super::super::offers::{Offers, Outline, Reader};
    use super::{Answer, EmittedUnit, Traced};
    use crate::units::{ModuleOutline, Offer};
    use crate::{Artifact, ArtifactKind};

    #[test]
    fn a_record_reads_back_and_a_torn_one_does_not() {
        let artifact = |id: &str, bytes: &[u8]| Artifact {
            id: id.into(),
            path: format!("{id}.js"),
            kind: ArtifactKind::Source,
            bytes: bytes.to_vec(),
        };
        let unit = EmittedUnit {
            artifacts: vec![
                artifact("a", b"one"),
                artifact("b", b""),
                artifact("c", b"3"),
            ],
            needs: vec!["List".into()],
            report: b"seen".to_vec(),
        };
        let reads = Reader::new(&Offers::new([])).reads();
        let unit = Traced { reads, unit };
        let bytes = unit.encode();
        let read = Traced::decode(bytes.clone()).expect("a whole record");
        assert_eq!(read.unit, unit.unit);
        assert!(Traced::decode(bytes[..bytes.len() - 1].to_vec()).is_none());
        assert!(Traced::decode([bytes, vec![0]].concat()).is_none());
    }

    #[test]
    fn an_answer_holds_while_the_offers_it_read_are_the_same() {
        let offers = |list: &[(&str, &str)]| {
            let offers = list.iter().map(|(name, value)| Offer {
                name: (*name).into(),
                value: value.as_bytes().to_vec(),
            });
            let outline = Outline::new(&ModuleOutline {
                summary: b"sum".to_vec(),
                offers: offers.collect(),
            });
            let kept = Outline::decode(outline.encode()).expect("a whole outline");
            assert_eq!(kept.summary(), b"sum");
            Offers::new([("M".to_owned(), kept)])
        };
        let reader = Reader::new(&offers(&[("a", "1"), ("b", "2")]));
        assert_eq!(reader.read("M", "a"), Some(&b"1"[..]));
        assert_eq!(reader.read("M", "c"), None);
        assert_eq!(reader.read("N", "a"), None);
        let reads = reader.reads();
        assert!(reads.hold(&offers(&[("a", "1"), ("b", "2")])));
        // what it did not read may change, go, or stand elsewhere
        assert!(reads.hold(&offers(&[("b", "3"), ("a", "1")])));
        assert!(reads.hold(&offers(&[("a", "1")])));
        assert!(!reads.hold(&offers(&[("a", "2"), ("b", "2")])));
        assert!(!reads.hold(&offers(&[("b", "2")])));
        // what it found missing is there now
        assert!(!reads.hold(&offers(&[("a", "1"), ("c", "")])));
        assert!(!reads.hold(&Offers::new([])));
    }
}
