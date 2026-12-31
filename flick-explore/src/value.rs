//! Values that a program wrote with `show`, read back by their type.

use flick_ir::{IrType, Lit, TypeRef};
use flick_spec::{Con, Machine, Place, Term};
use fln::{Value, parse_text};

use crate::inputs::made;

/// The value of the type that `text` shows. None when it shows no value of
/// it.
pub fn shown(machine: &Machine, ty: &TypeRef, text: &str) -> Option<Term> {
    typed(machine, ty, &parse(text)?)
}

/// Whether two values of one type show alike. A `NaN` is as another one, and
/// `-0` is not as `0`.
pub fn alike(left: &Term, right: &Term) -> bool {
    left.to_string() == right.to_string()
}

/// `show` differs from the notation of Flick's values: it puts a comma
/// between the fields of a record, not a semicolon, and no parentheses
/// around a negative argument. Its strings have the escapes of JSON. Two
/// floats that the notation has no number for get a name that no `show`
/// writes.
fn parse(text: &str) -> Option<Value> {
    let mut read = String::with_capacity(text.len());
    let mut open = Vec::new();
    let [mut string, mut negative] = [false; 2];
    let mut before = ' ';
    let mut rest = text;
    while let Some(c) = rest.chars().next() {
        if negative && !(c.is_ascii_alphanumeric() || matches!(c, '.' | '+' | '-')) {
            read.push(')');
            negative = false;
        }
        if string && c == '\\' {
            let (length, plain) = escape(rest)?;
            read.push_str(&plain);
            rest = &rest[length..];
            continue;
        }
        let odd = [("-Infinity", LEAST), ("-0", NEGATIVE_ZERO)].into_iter();
        let mut odd = odd.filter(|(sign, _)| {
            let after = rest.strip_prefix(sign);
            after.is_some_and(|after| !after.starts_with(|c: char| c == '.' || c.is_alphanumeric()))
        });
        if !string
            && !before.is_ascii_alphanumeric()
            && let Some((sign, name)) = odd.next()
        {
            read.push_str(name);
            rest = &rest[sign.len()..];
            before = '0';
            continue;
        }
        rest = &rest[c.len_utf8()..];
        match c {
            '"' => string = !string,
            _ if string => {}
            '{' | '[' | '(' => open.push(c),
            '}' | ']' | ')' => drop(open.pop()),
            '-' if !before.is_ascii_alphanumeric() => {
                read.push('(');
                negative = true;
            }
            _ => {}
        }
        let field = c == ',' && !string && open.last() == Some(&'{');
        read.push(if field { ';' } else { c });
        before = c;
    }
    if negative {
        read.push(')');
    }
    parse_text("value", &read).ok()
}

/// The escape of a string that `text` starts with, as the notation has it.
fn escape(text: &str) -> Option<(usize, String)> {
    Some(match text.chars().nth(1)? {
        'b' => (2, "\\u{8}".into()),
        'f' => (2, "\\u{c}".into()),
        'u' => (6, format!("\\u{{{}}}", text.get(2..6)?)),
        other => (1 + other.len_utf8(), format!("\\{other}")),
    })
}

const LEAST: &str = "Negative_infinity";
const NEGATIVE_ZERO: &str = "Negative_zero";

/// A float that `show` writes as a word.
fn word(name: &str) -> Option<f64> {
    Some(match name {
        "NaN" => f64::NAN,
        "Infinity" => f64::INFINITY,
        LEAST => f64::NEG_INFINITY,
        NEGATIVE_ZERO => -0.0,
        _ => return None,
    })
}

/// A recorded refusal, as [`refused`] writes one. It has a type of the
/// library around the machine's own reason, and a program has it from
/// `try_step` or from `model`.
pub fn refusal(machine: &Machine, text: &str) -> Option<String> {
    let value = parse(text)?;
    let why = value.as_constructor()?;
    match &why.args[..] {
        [] => Some(why.name.clone()),
        [reason] if why.name == DENIED => {
            let of = |ty: &TypeRef| typed(machine, ty, reason);
            let reason = of(machine.own_reason()).or_else(|| of(&machine.reason))?;
            Some(match stopped(&reason) {
                Some(plain) => plain,
                None => denied(&reason),
            })
        }
        _ => None,
    }
}

/// A refusal as `try_step` gives it. In `model`, which any code may take, a
/// reason of the machine is in a `Because` and a fault in an `Unsettled`.
pub fn refused(why: &Term) -> String {
    let Term::Con(_, held) = why else {
        return why.to_string();
    };
    match &held[..] {
        [reason] => stopped(reason).unwrap_or_else(|| denied(reason)),
        _ => why.to_string(),
    }
}

fn stopped(reason: &Term) -> Option<String> {
    match reason {
        Term::Con(con, held) if con.module == "Machine" && con.ty == "Stopped" => match &held[..] {
            [fault] if con.name == "Unsettled" => Some(fault.to_string()),
            [reason] => Some(denied(reason)),
            _ => None,
        },
        _ => None,
    }
}

/// The refusal that holds a reason of the machine.
const DENIED: &str = "Denied";

fn denied(reason: &Term) -> String {
    let con = Con {
        module: String::new(),
        ty: String::new(),
        name: DENIED.to_owned(),
        at: Place::default(),
    };
    Term::Con(con, vec![reason.clone()]).to_string()
}

fn typed(machine: &Machine, ty: &TypeRef, value: &Value) -> Option<Term> {
    let all = |types: &[TypeRef], values: &[Value]| -> Option<Vec<Term>> {
        let each = types.iter().zip(values);
        let read = each.map(|(ty, value)| typed(machine, ty, value)).collect();
        if types.len() == values.len() {
            read
        } else {
            None
        }
    };
    match (&**ty, value) {
        (IrType::Named { module, name, args }, Value::List(items)) => {
            let [item] = &args[..] else { return None };
            let read = items.iter().map(|one| typed(machine, item, one));
            let read: Option<_> = read.collect();
            read.filter(|_| module == "Prelude" && name == "List")
                .map(Term::List)
        }
        (IrType::Named { module, name, .. }, Value::Constructor(value))
            if module == "Prelude" && value.args.is_empty() && word(&value.name).is_some() =>
        {
            literal(name, &Value::Float(word(&value.name)?.into())).map(Term::Lit)
        }
        (IrType::Named { .. }, Value::Constructor(value)) => {
            let mut made = made(&machine.types, ty)?.into_iter();
            let (con, types) = made.find(|(con, _)| con.name == value.name)?;
            Some(Term::Con(con, all(&types?, &value.args)?))
        }
        (IrType::Named { module, name, .. }, value) if module == "Prelude" => {
            literal(name, value).map(Term::Lit)
        }
        (IrType::Tuple(types), Value::Tuple(items)) => all(types, items).map(Term::Tuple),
        (IrType::Tuple(types), Value::Unit) if types.is_empty() => Some(Term::Lit(Lit::Unit)),
        (IrType::Record { fields, tail: None }, Value::Record(given)) => {
            let read = |(label, ty): &(String, TypeRef)| {
                Some((label.clone(), typed(machine, ty, given.get(label)?)?))
            };
            let read: Option<_> = fields.iter().map(read).collect();
            read.filter(|_| given.len() == fields.len())
                .map(Term::record)
        }
        _ => None,
    }
}

/// The literal of a type of `Prelude`. `show` writes a whole `Float` without
/// a point.
#[expect(
    clippy::cast_possible_truncation,
    clippy::cast_precision_loss,
    reason = "a Float32 is shown with the digits that give it back"
)]
fn literal(ty: &str, value: &Value) -> Option<Lit> {
    Some(match (ty, value) {
        ("Bool", Value::Bool(value)) => Lit::Bool(*value),
        ("String", Value::String(value)) => Lit::String(value.clone()),
        ("Unit", Value::Unit) => Lit::Unit,
        ("BigInt", Value::BigInt(value)) => Lit::BigInt(value.to_string()),
        ("Float", Value::Float(value)) => Lit::Float(value.into_inner()),
        ("Float", Value::Int(value)) => Lit::Float(*value as f64),
        ("Float32", Value::Float(value)) => Lit::Float32(value.into_inner() as f32),
        ("Float32", Value::Int(value)) => Lit::Float32(*value as f32),
        ("Int", Value::Int(value)) => Lit::Int((*value).try_into().ok()?),
        ("Int8", Value::Int(value)) => Lit::Int8((*value).try_into().ok()?),
        ("Int16", Value::Int(value)) => Lit::Int16((*value).try_into().ok()?),
        ("Int64", Value::Int(value)) => Lit::Int64((*value).try_into().ok()?),
        ("UInt8", Value::Int(value)) => Lit::UInt8((*value).try_into().ok()?),
        ("UInt16", Value::Int(value)) => Lit::UInt16((*value).try_into().ok()?),
        ("UInt32", Value::Int(value)) => Lit::UInt32((*value).try_into().ok()?),
        ("UInt64", Value::Int(value)) => Lit::UInt64((*value).try_into().ok()?),
        _ => return None,
    })
}
