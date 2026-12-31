//! The bytes an answer is kept as. Its byte lists follow the rest of it as
//! they are: as numbers of a list they would take twice the room.

use std::mem;

use serde::Serialize;
use serde::de::DeserializeOwned;

use crate::BuildResult;
use crate::units::{EmissionPlan, EmittedUnit, Remainder};

pub(super) trait Answer: Sized {
    fn encode(&self) -> Vec<u8>;
    /// `None` for bytes [`Self::encode`] never gives.
    fn decode(bytes: &[u8]) -> Option<Self>;
}

impl Answer for Vec<u8> {
    fn encode(&self) -> Vec<u8> {
        self.clone()
    }

    fn decode(bytes: &[u8]) -> Option<Self> {
        Some(bytes.to_vec())
    }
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

impl Payloads for EmittedUnit {
    fn payloads(&mut self) -> Vec<&mut Vec<u8>> {
        let artifacts = self.artifacts.iter_mut().map(|a| &mut a.bytes);
        artifacts.chain([&mut self.report]).collect()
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

    fn decode(mut bytes: &[u8]) -> Option<Self> {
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
    use super::{Answer, EmittedUnit};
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
        let bytes = unit.encode();
        assert_eq!(EmittedUnit::decode(&bytes), Some(unit));
        assert_eq!(EmittedUnit::decode(&bytes[..bytes.len() - 1]), None);
        assert_eq!(EmittedUnit::decode(&[bytes, vec![0]].concat()), None);
    }
}
