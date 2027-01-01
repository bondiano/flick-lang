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
    let (stops, first) = (None, None);
    Words {
        reader,
        state,
        stops,
        first,
    }
    .of(term)
}

/// The expression for what a program computes, which ends the run of TLC where
/// it comes to something without one. Gives the reasons for that too. `first`
/// is one of the states.
pub fn computed(
    reader: &Reader<'_>,
    term: &Term,
    state: &str,
    first: &Term,
) -> (String, Vec<String>) {
    let (stops, first) = (Some(Vec::new()), Some(first));
    let mut words = Words {
        reader,
        state,
        stops,
        first,
    };
    let text = words.of(term).unwrap_or_else(|why| stop(&why));
    (text, words.stops.unwrap_or_default())
}

/// An expression whose value TLC asks for in vain: it tells why, and ends.
fn stop(why: &str) -> String {
    let plain = |c: char| if c.is_ascii_graphic() { c } else { ' ' };
    let why: String = why.chars().map(plain).collect();
    let why = why.replace('\\', "\\\\").replace('"', "\\\"");
    format!("Assert(FALSE, \"{why}\")")
}

struct Words<'s, 'a> {
    reader: &'s Reader<'a>,
    /// What the state is called.
    state: &'s str,
    /// What had no expression. None where nothing may be without one.
    stops: Option<Vec<String>>,
    /// A state that shows what is a text.
    first: Option<&'s Term>,
}

impl Words<'_, '_> {
    /// shortcut: a text that this state does not have is not seen, and TLC ends
    /// there without a reason of ours. Terms with their types would tell.
    fn is_text(&self, term: &Term) -> bool {
        let value = |first| term.clone().given(Given::State, first);
        (self.first).is_some_and(|first| matches!(value(first), Term::Lit(Lit::String(_))))
    }

    fn of(&mut self, term: &Term) -> Result<String, String> {
        match (self.say(term), &mut self.stops) {
            (Err(why), Some(stops)) => {
                let text = stop(&why);
                if !stops.contains(&why) {
                    stops.push(why);
                }
                Ok(text)
            }
            (text, _) => text,
        }
    }

    fn all(&mut self, terms: &[Term]) -> Result<Vec<String>, String> {
        terms.iter().map(|term| self.of(term)).collect()
    }

    fn say(&mut self, term: &Term) -> Result<String, String> {
        if let Some((list, most)) = term.most() {
            let list = self.of(list)?;
            return Ok(match most {
                0 => format!("({list} = <<>>)"),
                most => format!("(Len({list}) <= {most})"),
            });
        }
        Ok(match term {
            Term::Given(Given::State) => self.state.to_owned(),
            Term::Lit(lit) => literal(lit)?,
            Term::Con(con, fields) => {
                let mut parts = vec![text(&tag(self.reader, con))?];
                parts.extend(self.all(fields)?);
                format!("<<{}>>", parts.join(", "))
            }
            Term::Tuple(items) | Term::List(items) => {
                format!("<<{}>>", self.all(items)?.join(", "))
            }
            Term::Record(fields) if fields.is_empty() => "<<>>".to_owned(),
            Term::Record(fields) => {
                let fields = fields.iter().map(|(label, value)| {
                    Ok::<_, String>(format!("{} |-> {}", named(label)?, self.of(value)?))
                });
                let fields: Vec<String> = fields.collect::<Result<_, _>>()?;
                format!("[{}]", fields.join(", "))
            }
            Term::Field(value, label) => format!("{}.{}", self.of(value)?, named(label)?),
            Term::Item(value, index) => format!("{}[{}]", self.of(value)?, index + 1),
            Term::Rest(value, n) => {
                let list = self.of(value)?;
                format!("SubSeq({list}, {}, Len({list}))", n + 1)
            }
            Term::Length(_, value) => format!("Len({})", self.of(value)?),
            Term::Part(value, _, index) => format!("{}[{}]", self.of(value)?, index + 2),
            Term::Is(value, con) => format!(
                "({}[1] = {})",
                self.of(value)?,
                text(&tag(self.reader, con))?
            ),
            Term::Not(value) => format!("~{}", self.of(value)?),
            Term::Neg(Num::BigInt, value) => format!("(-{})", self.of(value)?),
            Term::Neg(Num::Int, value) if self.stops.is_some() => {
                format!("Minus(0, {})", self.of(value)?)
            }
            Term::If(test, yes, no) => {
                let [test, yes, no] = [self.of(test)?, self.of(yes)?, self.of(no)?];
                format!("(IF {test} THEN {yes} ELSE {no})")
            }
            Term::Binary(BinOp::Arith(op @ (Arith::Add | Arith::Sub), Num::Int), left, right)
                if self.stops.is_some() =>
            {
                let op = if *op == Arith::Add { "Plus" } else { "Minus" };
                format!("{op}({}, {})", self.of(left)?, self.of(right)?)
            }
            Term::Binary(BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge, left, right)
                if self.is_text(left) || self.is_text(right) =>
            {
                return Err("an order of texts, which TLC does not compute".to_owned());
            }
            Term::Binary(op, left, right) => {
                let op = match op {
                    // TLC stops at a product beyond 32 bits
                    BinOp::Arith(Arith::Mul, Num::Int) if self.stops.is_some() => "*",
                    op => operator(*op).ok_or_else(|| format!("`{}`", op.symbol()))?,
                };
                format!("({} {op} {})", self.of(left)?, self.of(right)?)
            }
            Term::Unsupported(why) => return Err(why.what.clone()),
            Term::Given(Given::Input) | Term::Neg(..) | Term::Function(_) => {
                return Err(format!("`{term}`"));
            }
        })
    }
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
