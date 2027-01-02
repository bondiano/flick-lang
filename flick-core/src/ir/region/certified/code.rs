//! The bytes of a result with evidence, `"flick:certified-ir:v1"`:
//!
//! ```text
//! [input, program, [[module, function, [step, ...], [fact, ...], evidence], ...]]
//! input = the SHA-256 of the bytes that the plugin got
//! program = the bytes of a `Program` of the IR
//! evidence = ["proof", bytes] | ["every-case"] | ["folds", bytes] | ["linear"]
//!          | ["steps", module, machine, number of states, digest of the states]
//! ```

use super::{Certified, Change, Claim, Offered};
use crate::ir::identity::{
    ArtifactHash, CborValue, DecodeLimits, SemanticRef, decode_frame, encode_canonical,
    encode_frame,
};
use crate::logic::rewrite::numbers::Folds;
use crate::logic::rewrite::proof::Proof;
use crate::logic::rewrite::{Basis, Profile, Reach};

const DOMAIN: &str = "flick:certified-ir:v1";

pub(in crate::ir::region) const LIMITS: DecodeLimits = DecodeLimits {
    max_bytes: 256 * 1024 * 1024,
    max_depth: 8,
    max_items: 262_144,
};

/// Why bytes are no result with evidence.
pub(in crate::ir::region) type Unread = String;

pub(in crate::ir::region) fn rows<'a, const N: usize>(
    value: &'a CborValue,
    what: &str,
) -> Result<&'a [CborValue; N], Unread> {
    let CborValue::Array(rows) = value else {
        return Err(format!("{what} is no list"));
    };
    (rows.as_slice().try_into()).map_err(|_| format!("{what} has another number of parts"))
}

pub(in crate::ir::region) fn each<T>(
    value: &CborValue,
    what: &str,
    read: impl Fn(&CborValue) -> Result<T, Unread>,
) -> Result<Vec<T>, Unread> {
    match value {
        CborValue::Array(rows) => rows.iter().map(read).collect(),
        _ => Err(format!("{what} is no list")),
    }
}

pub(in crate::ir::region) fn text(value: &CborValue) -> Result<String, Unread> {
    match value {
        CborValue::Text(text) => Ok(text.clone()),
        _ => Err("a name is no text".into()),
    }
}

pub(in crate::ir::region) fn number(value: &CborValue) -> Result<u64, Unread> {
    match value {
        CborValue::Unsigned(n) => Ok(*n),
        _ => Err("a number is none".into()),
    }
}

pub(in crate::ir::region) fn small(value: &CborValue) -> Result<u32, Unread> {
    u32::try_from(number(value)?).map_err(|_| "a number is too large".into())
}

fn size(value: &CborValue) -> Result<usize, Unread> {
    usize::try_from(number(value)?).map_err(|_| "a count is too large".into())
}

pub(in crate::ir::region) fn address<T: TryFrom<SemanticRef>>(
    value: &CborValue,
) -> Result<T, Unread> {
    let found = value.decode_semantic_ref().ok();
    (found.and_then(|found| found.try_into().ok())).ok_or_else(|| "a digest is none".into())
}

fn evidence(value: &CborValue) -> Result<Offered, Unread> {
    let CborValue::Array(rows) = value else {
        return Err("the evidence is no list".into());
    };
    let [CborValue::Text(kind), rest @ ..] = rows.as_slice() else {
        return Err("the evidence has no kind".into());
    };
    match (kind.as_str(), rest) {
        ("proof", [CborValue::Bytes(bytes)]) => match Proof::decode(bytes) {
            Ok(proof) => Ok(Offered::Proof(proof)),
            Err(why) => Err(why.to_string()),
        },
        ("every-case", []) => Ok(Offered::EveryCase),
        ("folds", [CborValue::Bytes(bytes)]) => match Folds::decode(bytes) {
            Ok(folds) => Ok(Offered::Folds(folds)),
            Err(why) => Err(why.to_string()),
        },
        ("linear", []) => Ok(Offered::Linear),
        ("steps", [module, name, states, CborValue::Bytes(digest)]) => Ok(Offered::Steps(Reach {
            machine: (text(module)?, text(name)?),
            states: size(states)?,
            digest: (digest.as_slice().try_into()).map_err(|_| "the digest has another length")?,
        })),
        _ => Err(format!("there is no evidence `{kind}` of this form")),
    }
}

fn change(value: &CborValue) -> Result<Change, Unread> {
    let [module, function, path, assumes, offered] = rows(value, "a change")?;
    Ok(Change {
        module: text(module)?,
        function: text(function)?,
        path: each(path, "a way", small)?,
        assumes: each(assumes, "the facts", text)?,
        evidence: evidence(offered)?,
    })
}

impl Offered {
    fn encode(&self) -> Option<CborValue> {
        Some(CborValue::Array(match self {
            Self::Proof(proof) => {
                vec![
                    "proof".into(),
                    CborValue::Bytes(proof.graph().encode().ok()?),
                ]
            }
            Self::EveryCase => vec!["every-case".into()],
            Self::Folds(folds) => vec!["folds".into(), CborValue::Bytes(folds.encode()?)],
            Self::Linear => vec!["linear".into()],
            Self::Steps(reach) => vec![
                "steps".into(),
                reach.machine.0.as_str().into(),
                reach.machine.1.as_str().into(),
                CborValue::Unsigned(u64::try_from(reach.states).ok()?),
                CborValue::Bytes(reach.digest.to_vec()),
            ],
        }))
    }
}

impl Offered {
    /// The digest of the evidence, or `None` when it has no bytes.
    pub(super) fn digest(&self) -> Option<ArtifactHash> {
        let bytes = encode_canonical(&self.encode()?);
        Some(ArtifactHash::from_payload(&bytes))
    }
}

impl Claim {
    pub(in crate::ir::region) fn write(&self) -> CborValue {
        let (basis, count) = match self.basis {
            Basis::Kernel => ("kernel", 0),
            Basis::Cases(n) => ("cases", n),
            Basis::Folds(n) => ("folds", n),
            Basis::Linear => ("linear", 0),
            Basis::Steps(n) => ("steps", n),
        };
        CborValue::Array(vec![
            self.module.as_str().into(),
            self.function.as_str().into(),
            CborValue::Array(self.path.iter().map(|step| (*step).into()).collect()),
            self.profile.name.into(),
            self.profile.version.into(),
            basis.into(),
            CborValue::Unsigned(u64::try_from(count).unwrap_or(u64::MAX)),
            CborValue::semantic_ref(self.evidence),
            CborValue::semantic_ref(self.key),
        ])
    }

    pub(in crate::ir::region) fn read(value: &CborValue) -> Result<Self, Unread> {
        let [
            module,
            function,
            path,
            profile,
            version,
            basis,
            count,
            evidence,
            key,
        ] = rows(value, "a claim")?;
        let named = (text(profile)?, small(version)?);
        Ok(Self {
            module: text(module)?,
            function: text(function)?,
            path: each(path, "a way", small)?,
            profile: Profile::find(&named.0, named.1)
                .ok_or_else(|| format!("there is no profile `{}` {}", named.0, named.1))?,
            basis: match (text(basis)?.as_str(), size(count)?) {
                ("kernel", 0) => Basis::Kernel,
                ("cases", n) => Basis::Cases(n),
                ("folds", n) => Basis::Folds(n),
                ("linear", 0) => Basis::Linear,
                ("steps", n) => Basis::Steps(n),
                (kind, _) => return Err(format!("there is no evidence `{kind}` of this form")),
            },
            evidence: address(evidence)?,
            key: address(key)?,
        })
    }
}

impl Certified {
    /// The result of a plugin, when `bytes` say that they are one. Other bytes
    /// are a program without evidence.
    ///
    /// # Errors
    ///
    /// Bytes past the limits, or a part of another form.
    pub fn read(bytes: &[u8]) -> Option<Result<Self, String>> {
        // after the heads of the frame and of its domain, a byte each
        if !bytes.get(2..)?.starts_with(DOMAIN.as_bytes()) {
            return None;
        }
        let read = || {
            let frame = decode_frame(bytes, DOMAIN, 1, LIMITS).map_err(|why| why.to_string())?;
            let [input, program, changes] = rows(&frame.payload, "the result")?;
            let (CborValue::Bytes(input), CborValue::Bytes(program)) = (input, program) else {
                return Err("the digest and the program are bytes".into());
            };
            let digest = input.as_slice().try_into();
            Ok(Self {
                input: digest.map_err(|_| "the digest has another length")?,
                program: program.clone(),
                changes: each(changes, "the changes", change)?,
            })
        };
        Some(read())
    }

    /// The bytes that [`Self::read`] takes, or `None` for a proof or a literal
    /// that has none.
    pub fn encode(&self) -> Option<Vec<u8>> {
        let changes = self.changes.iter().map(|change| {
            let texts = |all: &[String]| all.iter().map(|text| text.as_str().into()).collect();
            Some(CborValue::Array(vec![
                change.module.as_str().into(),
                change.function.as_str().into(),
                CborValue::Array(change.path.iter().map(|step| (*step).into()).collect()),
                CborValue::Array(texts(&change.assumes)),
                change.evidence.encode()?,
            ]))
        });
        let payload = CborValue::Array(vec![
            CborValue::Bytes(self.input.to_vec()),
            CborValue::Bytes(self.program.clone()),
            CborValue::Array(changes.collect::<Option<_>>()?),
        ]);
        encode_frame(DOMAIN, 1, &payload).ok()
    }
}
