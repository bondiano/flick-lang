//! Values and conditions of Flick as expressions of TLA+. A constructor is a
//! sequence that begins with its name, a list and a tuple are sequences, and a
//! record is a record. Two values of one type are equal in TLA+ when they are
//! in Flick. An error has its module in its name, as one type may have errors of
//! several modules.

use flick_ir::{Arith, BinOp, Lit, Num};
use flick_spec::{Con, Given, Reader, Term};
use serde_json::{Value, json};

/// The expression for a term. `state` stands for what a condition is given.
/// An error names what TLA+ cannot say, or TLC cannot compute.
pub fn expression(reader: &Reader<'_>, term: &Term, state: &str) -> Result<String, String> {
    let of = |term: &Term| expression(reader, term, state);
    let all = |terms: &[Term]| terms.iter().map(of).collect::<Result<Vec<_>, _>>();
    Ok(match term {
        Term::Given(Given::State) => state.to_owned(),
        Term::Lit(lit) => literal(lit)?,
        Term::Con(con, fields) => {
            let mut parts = vec![text(&tag(reader, con))?];
            parts.extend(all(fields)?);
            format!("<<{}>>", parts.join(", "))
        }
        Term::Tuple(items) | Term::List(items) => format!("<<{}>>", all(items)?.join(", ")),
        Term::Record(fields) if fields.is_empty() => "<<>>".to_owned(),
        Term::Record(fields) => {
            let fields = fields.iter().map(|(label, value)| {
                Ok::<_, String>(format!("{} |-> {}", named(label)?, of(value)?))
            });
            let fields: Vec<String> = fields.collect::<Result<_, _>>()?;
            format!("[{}]", fields.join(", "))
        }
        Term::Field(value, label) => format!("{}.{}", of(value)?, named(label)?),
        Term::Item(value, index) => format!("{}[{}]", of(value)?, index + 1),
        Term::Part(value, _, index) => format!("{}[{}]", of(value)?, index + 2),
        Term::Is(value, con) => format!("({}[1] = {})", of(value)?, text(&tag(reader, con))?),
        Term::Not(value) => format!("~{}", of(value)?),
        Term::Neg(Num::BigInt, value) => format!("(-{})", of(value)?),
        Term::If(test, yes, no) => {
            format!("(IF {} THEN {} ELSE {})", of(test)?, of(yes)?, of(no)?)
        }
        Term::Binary(op, left, right) => {
            let op = operator(*op).ok_or_else(|| format!("`{}`", op.symbol()))?;
            format!("({} {op} {})", of(left)?, of(right)?)
        }
        Term::Unsupported(why) => return Err(why.what.clone()),
        Term::Given(Given::Input) | Term::Neg(..) | Term::Function(_) => {
            return Err(format!("`{term}`"));
        }
    })
}

/// The name of a constructor in a module.
fn tag(reader: &Reader<'_>, con: &Con) -> String {
    let declared = reader.declaration(&con.module, &con.ty);
    if declared.is_some_and(|ty| ty.error) {
        format!("{}.{}", con.module, con.name)
    } else {
        con.name.clone()
    }
}

/// A value as TLC writes it in JSON. None for one that a module cannot have.
pub fn written(reader: &Reader<'_>, term: &Term) -> Option<Value> {
    let of = |term: &Term| written(reader, term);
    let all = |terms: &[Term]| terms.iter().map(of).collect::<Option<Vec<_>>>();
    Some(match term {
        Term::Lit(Lit::Bool(value)) => json!(value),
        Term::Lit(Lit::String(value)) => json!(value),
        Term::Lit(Lit::Unit) => json!([]),
        Term::Lit(lit) => json!(number(lit)?.parse::<i32>().ok()?),
        Term::Con(con, fields) => {
            let mut parts = vec![json!(tag(reader, con))];
            parts.extend(all(fields)?);
            json!(parts)
        }
        Term::Tuple(items) | Term::List(items) => json!(all(items)?),
        Term::Record(fields) if fields.is_empty() => json!([]),
        Term::Record(fields) => {
            let fields = (fields.iter()).map(|(label, value)| Some((label.clone(), of(value)?)));
            Value::Object(fields.collect::<Option<_>>()?)
        }
        _ => return None,
    })
}

/// Why a formula that TLA+ has words for is not one that TLC computes.
pub const BEYOND: &str = "a number beyond 32 bits or an order of texts, which TLC does not compute";

/// The parts of a formula that TLC may be unable to compute: what is put in
/// order, and the numbers.
pub fn measured(formula: &Term) -> Vec<Term> {
    let mut parts = Vec::new();
    let _ = formula.clone().rebuilt(&mut |term| {
        match term {
            Term::Binary(BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge, left, right) => {
                parts.extend([(**left).clone(), (**right).clone()]);
            }
            Term::Binary(BinOp::Arith(..), ..) | Term::Neg(..) => parts.push(term.clone()),
            _ => {}
        }
        None
    });
    parts
}

/// Whether TLC computes these parts in `state`. One without a value there is
/// behind a condition that does not hold.
pub fn is_computed(parts: &[Term], state: &Term) -> bool {
    // the conditions of a spec compute with numbers of any size, and a product
    // of two that have one would be reduced within it
    let state = state.clone().unbounded();
    let value = |part: &Term| part.clone().unbounded().given(Given::State, &state);
    let mut values = parts.iter().map(value);
    values.all(|value| match value {
        Term::Lit(Lit::String(_)) => false,
        Term::Lit(lit) => literal(&lit).is_ok(),
        _ => true,
    })
}

const fn operator(op: BinOp) -> Option<&'static str> {
    Some(match op {
        BinOp::Or => "\\/",
        BinOp::And => "/\\",
        BinOp::Eq | BinOp::Same => "=",
        BinOp::NotEq | BinOp::NotSame => "#",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        BinOp::ListConcat => "\\o",
        BinOp::Arith(Arith::Add, Num::BigInt) => "+",
        BinOp::Arith(Arith::Sub, Num::BigInt) => "-",
        BinOp::Arith(Arith::Mul, Num::BigInt) => "*",
        // TLA+ never wraps a sum around, rounds a quotient down where Flick
        // rounds to zero, and TLC can only compare texts
        BinOp::Arith(..) | BinOp::Concat => return None,
    })
}

fn literal(lit: &Lit) -> Result<String, String> {
    let digits = match lit {
        Lit::Bool(value) => return Ok(if *value { "TRUE" } else { "FALSE" }.to_owned()),
        Lit::Unit => return Ok("<<>>".to_owned()),
        Lit::String(value) => return text(value),
        lit => number(lit).ok_or_else(|| format!("{}, a `Float`", Term::Lit(lit.clone())))?,
    };
    match digits.parse::<i32>() {
        // the number without its sign is too large for TLC
        Ok(i32::MIN) => Ok(format!("(-{} - 1)", i32::MAX)),
        Ok(x) if x < 0 => Ok(format!("({x})")),
        Ok(_) => Ok(digits),
        Err(_) => Err(format!("{digits}, which TLC has no number for")),
    }
}

/// The digits of a whole number.
fn number(lit: &Lit) -> Option<String> {
    Some(match lit {
        Lit::Int(x) => x.to_string(),
        Lit::Int8(x) => x.to_string(),
        Lit::Int16(x) => x.to_string(),
        Lit::Int64(x) => x.to_string(),
        Lit::UInt8(x) => x.to_string(),
        Lit::UInt16(x) => x.to_string(),
        Lit::UInt32(x) => x.to_string(),
        Lit::UInt64(x) => x.to_string(),
        Lit::BigInt(digits) => digits.clone(),
        Lit::Bool(_) | Lit::Unit | Lit::String(_) | Lit::Float(_) | Lit::Float32(_) => return None,
    })
}

/// A string of TLA+, whose characters are those that every keyboard has.
fn text(value: &str) -> Result<String, String> {
    let plain = |c: char| c.is_ascii_graphic() || c == ' ';
    if !value.chars().all(plain) {
        return Err(format!("{value:?}, which TLC has no text for"));
    }
    let value = value.replace('\\', "\\\\").replace('"', "\\\"");
    Ok(format!("\"{value}\""))
}

/// The label of a record.
fn named(label: &str) -> Result<&str, String> {
    let known = label.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        && label.starts_with(|c: char| c.is_ascii_lowercase());
    known
        .then_some(label)
        .ok_or_else(|| format!("the label `{label}`"))
}

#[cfg(test)]
mod tests {
    use flick_spec::{Con, Place};

    use super::*;

    fn int(x: i32) -> Term {
        Term::Lit(Lit::Int(x))
    }

    fn con(name: &str, fields: Vec<Term>) -> Term {
        let con = Con {
            module: "App".into(),
            ty: "Phase".into(),
            name: name.into(),
            at: Place::default(),
        };
        Term::Con(con, fields)
    }

    /// A reader of no modules.
    fn nothing() -> Reader<'static> {
        Reader::new(|_| None)
    }

    #[test]
    fn a_value_is_written_by_its_shape() {
        let value = Term::record(vec![
            (
                "phase".into(),
                con("Failed", vec![con("Lost", vec![]), int(-3)]),
            ),
            ("items".into(), Term::List(vec![int(1), int(i32::MIN)])),
            ("text".into(), Term::Lit(Lit::String("a \"b\" \\".into()))),
            ("empty".into(), Term::record(vec![])),
        ]);
        assert_eq!(
            expression(&nothing(), &value, "s").as_deref(),
            Ok(
                r#"[empty |-> <<>>, items |-> <<1, (-2147483647 - 1)>>, phase |-> <<"Failed", <<"Lost">>, (-3)>>, text |-> "a \"b\" \\"]"#
            )
        );
    }

    #[test]
    fn a_condition_reads_the_parts_of_its_state() {
        let Term::Con(failed, _) = con("Failed", vec![]) else {
            unreachable!()
        };
        let phase = Term::Given(Given::State).field("phase");
        let lost = Term::Is(Box::new(phase.clone()), failed.clone());
        let code = Term::Part(Box::new(phase), failed, 0);
        let less = BinOp::Lt;
        let sum = Term::Binary(
            BinOp::Arith(Arith::Add, Num::BigInt),
            Box::new(code),
            Box::new(int(1)),
        );
        let small = Term::Binary(less, Box::new(sum), Box::new(int(4)));
        let both = Term::Binary(BinOp::And, Box::new(lost), Box::new(small));
        assert_eq!(
            expression(&nothing(), &both, "s").as_deref(),
            Ok("((s.phase[1] = \"Failed\") /\\ ((s.phase[2] + 1) < 4))")
        );
    }

    #[test]
    fn what_tlc_cannot_compute_is_refused() {
        let wraps = BinOp::Arith(Arith::Add, Num::Int);
        let quotient = BinOp::Arith(Arith::Div, Num::BigInt);
        for term in [
            Term::Lit(Lit::Int64(1 << 40)),
            Term::Lit(Lit::Float(0.5)),
            Term::Lit(Lit::String("ключ".into())),
            Term::Binary(quotient, Box::new(int(-7)), Box::new(int(2))),
            Term::Binary(wraps, Box::new(int(i32::MAX)), Box::new(int(1))),
        ] {
            assert!(expression(&nothing(), &term, "s").is_err(), "{term}");
        }
    }
}
