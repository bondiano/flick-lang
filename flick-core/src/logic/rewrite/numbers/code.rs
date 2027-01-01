//! The bytes of a certificate of literals, `"flick:number-folds:v1"`.

use flick_ir::{Arith, BinOp, Lit, Num};

use super::{Fold, Folds, Operator, held, integer};
use crate::canonical::cbor::{CborValue, DecodeLimits, FrameError, decode_frame, encode_frame};

const DOMAIN: &str = "flick:number-folds:v1";

const LIMITS: DecodeLimits = DecodeLimits {
    max_bytes: 1024 * 1024,
    max_depth: 8,
    max_items: 65_536,
};

const NUMBERS: [(Num, &str); 10] = [
    (Num::Int, "Int"),
    (Num::Int8, "Int8"),
    (Num::Int16, "Int16"),
    (Num::Int64, "Int64"),
    (Num::UInt8, "UInt8"),
    (Num::UInt16, "UInt16"),
    (Num::UInt32, "UInt32"),
    (Num::UInt64, "UInt64"),
    (Num::Float, "Float"),
    (Num::Float32, "Float32"),
];

const ARITHMETIC: [(Arith, &str); 5] = [
    (Arith::Add, "add"),
    (Arith::Sub, "sub"),
    (Arith::Mul, "mul"),
    (Arith::Div, "div"),
    (Arith::Rem, "rem"),
];

const COMPARISONS: [(BinOp, &str); 8] = [
    (BinOp::Eq, "eq"),
    (BinOp::NotEq, "not-eq"),
    (BinOp::Same, "same"),
    (BinOp::NotSame, "not-same"),
    (BinOp::Lt, "lt"),
    (BinOp::Le, "le"),
    (BinOp::Gt, "gt"),
    (BinOp::Ge, "ge"),
];

fn name<T: PartialEq>(table: &[(T, &'static str)], of: &T) -> Option<CborValue> {
    let found = table.iter().find(|(key, _)| key == of);
    found.map(|(_, name)| (*name).into())
}

fn named<T: Copy>(table: &[(T, &str)], name: &CborValue) -> Option<T> {
    let CborValue::Text(name) = name else {
        return None;
    };
    let found = table.iter().find(|(_, text)| *text == &**name);
    found.map(|(key, _)| *key)
}

fn operator(operator: Operator) -> Option<CborValue> {
    Some(CborValue::Array(match operator {
        Operator::Neg(num) => vec!["neg".into(), name(&NUMBERS, &num)?],
        Operator::Binary(BinOp::Arith(op, num)) => {
            vec![name(&ARITHMETIC, &op)?, name(&NUMBERS, &num)?]
        }
        Operator::Binary(op) => vec![name(&COMPARISONS, &op)?],
    }))
}

fn to_operator(row: &CborValue) -> Option<Operator> {
    match rows(row)? {
        [op] => named(&COMPARISONS, op).map(Operator::Binary),
        [CborValue::Text(op), num] if &**op == "neg" => named(&NUMBERS, num).map(Operator::Neg),
        [op, num] => {
            let (op, num) = (named(&ARITHMETIC, op)?, named(&NUMBERS, num)?);
            Some(Operator::Binary(BinOp::Arith(op, num)))
        }
        _ => None,
    }
}

/// A truth value, or the type of a number with its bits.
fn literal(literal: &Lit) -> Option<CborValue> {
    let (num, bits) = match literal {
        Lit::Bool(b) => return Some(CborValue::Bool(*b)),
        Lit::Float(x) => (Num::Float, x.to_bits()),
        Lit::Float32(x) => (Num::Float32, x.to_bits().into()),
        _ => {
            let held = |num: Num| Some((num, held(literal, num)?));
            let (num, n) = Num::ALL.into_iter().find_map(held)?;
            (num, u64::try_from(n.rem_euclid(1 << 64)).ok()?)
        }
    };
    let row = vec![name(&NUMBERS, &num)?, CborValue::Unsigned(bits)];
    Some(CborValue::Array(row))
}

fn to_literal(value: &CborValue) -> Option<Lit> {
    if let CborValue::Bool(b) = value {
        return Some(Lit::Bool(*b));
    }
    let [num, CborValue::Unsigned(bits)] = rows(value)? else {
        return None;
    };
    match named(&NUMBERS, num)? {
        Num::Float => Some(Lit::Float(f64::from_bits(*bits))),
        Num::Float32 => Some(Lit::Float32(f32::from_bits((*bits).try_into().ok()?))),
        num => integer((*bits).into(), num),
    }
}

fn rows(value: &CborValue) -> Option<&[CborValue]> {
    match value {
        CborValue::Array(rows) => Some(rows),
        _ => None,
    }
}

impl Folds {
    /// The certificate in its one form, or `None` for an operator or a literal
    /// that no rule is about.
    pub fn encode(&self) -> Option<Vec<u8>> {
        let steps = self.steps.iter().map(|fold| {
            let operands: Option<Vec<_>> = fold.operands.iter().map(literal).collect();
            let row = [
                operator(fold.operator)?,
                CborValue::Array(operands?),
                literal(&fold.result)?,
            ];
            Some(CborValue::Array(row.into()))
        });
        let steps = CborValue::Array(steps.collect::<Option<_>>()?);
        let payload = CborValue::Array(vec![CborValue::Unsigned(self.policy.into()), steps]);
        encode_frame(DOMAIN, 1, &payload).ok()
    }

    /// # Errors
    ///
    /// Bytes past the limits, of another frame, or that [`Self::encode`] would
    /// not write.
    pub fn decode(bytes: &[u8]) -> Result<Self, FrameError> {
        let frame = decode_frame(bytes, DOMAIN, 1, LIMITS)?;
        let read = || {
            let [CborValue::Unsigned(policy), steps] = rows(&frame.payload)? else {
                return None;
            };
            let steps = rows(steps)?.iter().map(|step| {
                let [operator, operands, result] = rows(step)? else {
                    return None;
                };
                Some(Fold {
                    operator: to_operator(operator)?,
                    operands: rows(operands)?
                        .iter()
                        .map(to_literal)
                        .collect::<Option<_>>()?,
                    result: to_literal(result)?,
                })
            });
            Some(Self {
                policy: (*policy).try_into().ok()?,
                steps: steps.collect::<Option<_>>()?,
            })
        };
        (read().filter(|folds| folds.encode().as_deref() == Some(bytes)))
            .ok_or(FrameError::InvalidStructure)
    }
}
