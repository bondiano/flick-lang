//! The bytes an answer is kept as. Its byte lists follow the rest of it as
//! they are: as numbers of a list they would take twice the room.

use std::mem;

use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};

use super::offers::{Outline, Reads};
use crate::shared::Shared;
use crate::units::{Conclusion, EmissionPlan, EmittedUnit, ModuleOutline, Remainder};
use crate::{BuildResult, sha256};

pub(super) trait Answer: Sized {
    fn encode(&self) -> Vec<u8>;
    /// `None` for bytes [`Self::encode`] never gives.
    fn decode(bytes: Shared) -> Option<Self>;
}

/// An emitted unit with the offers it depends on.
#[derive(Clone, Serialize, Deserialize)]
pub(super) struct Traced {
    pub reads: Reads,
    /// Without its report and its offers.
    pub unit: EmittedUnit,
    #[serde(skip)]
    pub report: Shared,
    pub report_digest: String,
    /// The outline of its offers as it is kept, or nothing.
    #[serde(skip)]
    pub offers: Shared,
}

impl Traced {
    pub fn new(reads: Reads, mut unit: EmittedUnit) -> Self {
        let offers = mem::take(&mut unit.offers);
        let outline = ModuleOutline {
            summary: vec![],
            offers,
        };
        let offers = if outline.offers.is_empty() {
            vec![]
        } else {
            Outline::new(&outline).encode()
        };
        let report = mem::take(&mut unit.report);
        Self {
            reads,
            unit,
            report_digest: sha256(&report),
            report: report.into(),
            offers: offers.into(),
        }
    }
}

/// A record whose byte lists are kept apart.
trait Payloads: Clone + Serialize + DeserializeOwned {
    fn payloads(&mut self) -> Vec<Payload<'_>>;
}

enum Payload<'a> {
    Own(&'a mut Vec<u8>),
    /// One that stays where the answer was read to.
    Shared(&'a mut Shared),
}

impl Payload<'_> {
    fn take(self) -> Shared {
        match self {
            Self::Own(bytes) => mem::take(bytes).into(),
            Self::Shared(bytes) => mem::take(bytes),
        }
    }

    fn put(self, bytes: Shared) {
        match self {
            Self::Own(place) => *place = bytes.to_vec(),
            Self::Shared(place) => *place = bytes,
        }
    }
}

impl Payloads for EmissionPlan {
    fn payloads(&mut self) -> Vec<Payload<'_>> {
        let facts = (self.units.iter_mut()).map(|unit| Payload::Own(&mut unit.facts));
        let rest = match &mut self.rest {
            Remainder::Known(result) => result.payloads(),
            Remainder::Closing(facts) => vec![Payload::Own(facts)],
        };
        facts.chain(rest).collect()
    }
}

impl Payloads for BuildResult {
    fn payloads(&mut self) -> Vec<Payload<'_>> {
        let artifacts = self.artifacts.iter_mut();
        artifacts.map(|a| Payload::Own(&mut a.bytes)).collect()
    }
}

impl Payloads for Conclusion {
    fn payloads(&mut self) -> Vec<Payload<'_>> {
        match self {
            Self::Finished(result) => result.payloads(),
            Self::More(plan) => plan.payloads(),
        }
    }
}

impl Payloads for Traced {
    fn payloads(&mut self) -> Vec<Payload<'_>> {
        let artifacts = self.unit.artifacts.iter_mut();
        let apart = [&mut self.report, &mut self.offers].map(Payload::Shared);
        (artifacts.map(|a| Payload::Own(&mut a.bytes)))
            .chain(apart)
            .collect()
    }
}

impl<T: Payloads> Answer for T {
    fn encode(&self) -> Vec<u8> {
        let mut record = self.clone();
        let payloads: Vec<_> = record.payloads().into_iter().map(Payload::take).collect();
        let lengths: Vec<_> = payloads.iter().map(|payload| payload.len()).collect();
        let mut out = Vec::new();
        ciborium::into_writer(&(record, lengths), &mut out).expect("a plain record encodes");
        for payload in payloads {
            out.extend_from_slice(&payload);
        }
        out
    }

    fn decode(bytes: Shared) -> Option<Self> {
        let mut rest = &bytes[..];
        let (mut record, lengths): (T, Vec<usize>) = ciborium::from_reader(&mut rest).ok()?;
        let mut at = bytes.len() - rest.len();
        let payloads = record.payloads();
        if payloads.len() != lengths.len() {
            return None;
        }
        for (payload, length) in payloads.into_iter().zip(lengths) {
            let end = at.checked_add(length)?;
            payload.put(bytes.part(at..end)?);
            at = end;
        }
        (at == bytes.len()).then_some(record)
    }
}

#[cfg(test)]
mod tests {
    use super::super::offers::{Offers, Outline, Reader};
    use super::{Answer, EmittedUnit, Traced};
    use crate::units::{ModuleOutline, Offer};
    use crate::{Artifact, ArtifactKind};

    fn offer(name: &str, value: &str) -> Offer {
        Offer {
            name: name.into(),
            value: value.as_bytes().to_vec(),
        }
    }

    fn outline(list: &[(&str, &str)]) -> (String, Outline) {
        let outline = Outline::new(&ModuleOutline {
            summary: b"sum".to_vec(),
            offers: list
                .iter()
                .map(|(name, value)| offer(name, value))
                .collect(),
        });
        let kept = Outline::decode(outline.encode().into()).expect("a whole outline");
        assert_eq!(kept.summary(), b"sum");
        ("M".to_owned(), kept)
    }

    fn offers(list: &[(&str, &str)]) -> Offers {
        let mut offers = Offers::default();
        offers.add([outline(list)]);
        offers
    }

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
            offers: vec![offer("later", "4")],
        };
        let unit = Traced::new(Reader::new(&Offers::default()).reads(), unit);
        let bytes = unit.encode();
        let read = Traced::decode(bytes.clone().into()).expect("a whole record");
        assert_eq!(read.unit, unit.unit);
        assert_eq!(
            (&*read.report, &*read.offers),
            (&b"seen"[..], &*unit.offers)
        );
        assert_eq!(read.report_digest, unit.report_digest);
        assert!(Traced::decode(bytes[..bytes.len() - 1].to_vec().into()).is_none());
        assert!(Traced::decode([bytes, vec![0]].concat().into()).is_none());
    }

    #[test]
    fn an_answer_holds_while_the_offers_it_read_are_the_same() {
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
        assert!(!reads.hold(&Offers::default()));
    }

    #[test]
    fn a_later_offer_takes_the_place_of_an_earlier_one() {
        let mut both = offers(&[("a", "1"), ("b", "2")]);
        let earlier = Reader::new(&both);
        both.add([outline(&[("a", "3")])]);
        assert_eq!(earlier.read("M", "a"), Some(&b"1"[..]));
        let later = Reader::new(&both);
        assert_eq!(later.read("M", "a"), Some(&b"3"[..]));
        assert_eq!(later.read("M", "b"), Some(&b"2"[..]));
        assert!(later.reads().hold(&both));
        assert!(!earlier.reads().hold(&both));
    }
}
