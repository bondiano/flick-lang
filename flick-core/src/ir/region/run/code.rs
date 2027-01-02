//! The bytes of a run, `"flick:optimizer-run:v1"`:
//!
//! ```text
//! [request, outcome, report]
//! request = [plugin, component, input]
//! outcome = ["program", result, [claim, ...]] | ["machines", two, []] | ["nothing", why, []]
//! result = the bytes of a result with evidence
//! two = two machines and the pairs of their states, as JSON
//! report = [[[metric, before, after], ...],
//!           [[metric, environment, [run, ...], [run, ...]], ...],
//!           [policy, version, met] | null,
//!           [grammar, version, tried, whole] | null,
//!           [text, ...]]
//! ```

use super::{Coverage, Estimate, Feasibility, Measurement, Outcome, Report, Request, Run};
use crate::canonical::cbor::{CborValue, decode_frame, encode_frame};
use crate::ir::region::certified::code::{
    LIMITS, Unread, address, each, number, rows, small, text,
};
use crate::ir::region::certified::{Certified, Claim};

const DOMAIN: &str = "flick:optimizer-run:v1";

fn flag(value: &CborValue) -> Result<bool, Unread> {
    match value {
        CborValue::Bool(flag) => Ok(*flag),
        _ => Err("an answer is not yes or no".into()),
    }
}

fn maybe<T>(
    value: &CborValue,
    read: impl FnOnce(&CborValue) -> Result<T, Unread>,
) -> Result<Option<T>, Unread> {
    match value {
        CborValue::Null => Ok(None),
        value => read(value).map(Some),
    }
}

fn list<T>(items: &[T], write: impl Fn(&T) -> CborValue) -> CborValue {
    CborValue::Array(items.iter().map(write).collect())
}

fn numbers(items: &[u64]) -> CborValue {
    list(items, |n| CborValue::Unsigned(*n))
}

impl Request {
    fn write(&self) -> CborValue {
        CborValue::Array(vec![
            self.plugin.as_str().into(),
            CborValue::semantic_ref(self.component),
            CborValue::semantic_ref(self.input),
        ])
    }

    fn read(value: &CborValue) -> Result<Self, Unread> {
        let [plugin, component, input] = rows(value, "the request")?;
        Ok(Self {
            plugin: text(plugin)?,
            component: address(component)?,
            input: address(input)?,
        })
    }
}

impl Outcome {
    fn write(&self) -> Option<CborValue> {
        Some(CborValue::Array(match self {
            Self::Program { result, claims } => vec![
                "program".into(),
                CborValue::Bytes(result.encode()?),
                list(claims, Claim::write),
            ],
            Self::Machines(claim) => {
                let none = CborValue::Array(Vec::new());
                let bytes = serde_json::to_vec(claim).ok()?;
                vec!["machines".into(), CborValue::Bytes(bytes), none]
            }
            Self::Nothing(why) => {
                let none = CborValue::Array(Vec::new());
                vec!["nothing".into(), why.as_str().into(), none]
            }
        }))
    }

    fn read(value: &CborValue) -> Result<Self, Unread> {
        let [kind, first, claims] = rows(value, "the outcome")?;
        let claims = each(claims, "the claims", Claim::read)?;
        match (text(kind)?.as_str(), first) {
            ("program", CborValue::Bytes(bytes)) => Ok(Self::Program {
                result: Certified::read(bytes).ok_or("the result has no evidence")??,
                claims,
            }),
            ("machines", CborValue::Bytes(bytes)) if claims.is_empty() => {
                let claim = serde_json::from_slice(bytes);
                Ok(Self::Machines(
                    claim.map_err(|why| format!("the machines: {why}"))?,
                ))
            }
            ("nothing", why) if claims.is_empty() => Ok(Self::Nothing(text(why)?)),
            (kind, _) => Err(format!("there is no outcome `{kind}` of this form")),
        }
    }
}

impl Report {
    fn write(&self) -> CborValue {
        CborValue::Array(vec![
            list(&self.estimates, |it| {
                CborValue::Array(vec![
                    it.metric.as_str().into(),
                    CborValue::Unsigned(it.before),
                    CborValue::Unsigned(it.after),
                ])
            }),
            list(&self.measurements, |it| {
                CborValue::Array(vec![
                    it.metric.as_str().into(),
                    it.environment.as_str().into(),
                    numbers(&it.before),
                    numbers(&it.after),
                ])
            }),
            (self.feasibility.as_ref()).map_or(CborValue::Null, |it| {
                let met = CborValue::Bool(it.met);
                CborValue::Array(vec![it.policy.as_str().into(), it.version.into(), met])
            }),
            (self.coverage.as_ref()).map_or(CborValue::Null, |it| {
                CborValue::Array(vec![
                    it.grammar.as_str().into(),
                    it.version.into(),
                    CborValue::Unsigned(it.tried),
                    CborValue::Bool(it.whole),
                ])
            }),
            list(&self.unresolved, |it| it.as_str().into()),
        ])
    }

    fn read(value: &CborValue) -> Result<Self, Unread> {
        let [estimates, measurements, feasibility, coverage, unresolved] =
            rows(value, "the report")?;
        Ok(Self {
            estimates: each(estimates, "the estimates", |value| {
                let [metric, before, after] = rows(value, "an estimate")?;
                Ok(Estimate {
                    metric: text(metric)?,
                    before: number(before)?,
                    after: number(after)?,
                })
            })?,
            measurements: each(measurements, "the measurements", |value| {
                let [metric, environment, before, after] = rows(value, "a measurement")?;
                Ok(Measurement {
                    metric: text(metric)?,
                    environment: text(environment)?,
                    before: each(before, "the runs", number)?,
                    after: each(after, "the runs", number)?,
                })
            })?,
            feasibility: maybe(feasibility, |value| {
                let [policy, version, met] = rows(value, "the policy")?;
                Ok(Feasibility {
                    policy: text(policy)?,
                    version: small(version)?,
                    met: flag(met)?,
                })
            })?,
            coverage: maybe(coverage, |value| {
                let [grammar, version, tried, whole] = rows(value, "the grammar")?;
                Ok(Coverage {
                    grammar: text(grammar)?,
                    version: small(version)?,
                    tried: number(tried)?,
                    whole: flag(whole)?,
                })
            })?,
            unresolved: each(unresolved, "what is left", text)?,
        })
    }
}

impl Run {
    /// # Errors
    ///
    /// Bytes past the limits, of another frame or version, or of another form.
    pub fn decode(bytes: &[u8]) -> Result<Self, String> {
        let frame = decode_frame(bytes, DOMAIN, 1, LIMITS).map_err(|why| why.to_string())?;
        let [request, outcome, report] = rows(&frame.payload, "the run")?;
        Ok(Self {
            request: Request::read(request)?,
            outcome: Outcome::read(outcome)?,
            report: Report::read(report)?,
        })
    }

    /// The bytes that [`Self::decode`] takes, or `None` for evidence that has
    /// none.
    pub fn encode(&self) -> Option<Vec<u8>> {
        let parts = vec![
            self.request.write(),
            self.outcome.write()?,
            self.report.write(),
        ];
        encode_frame(DOMAIN, 1, &CborValue::Array(parts)).ok()
    }
}
