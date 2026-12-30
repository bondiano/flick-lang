//! Values that a program wrote with `show`, read back by their type.

use flick_ir::{IrType, Lit, TypeRef};
use flick_spec::{Machine, Term};
use fln::{Value, parse_text};

use crate::inputs::made;

/// The value of the type that `text` shows. None when it shows no value of
/// it.
pub fn shown(machine: &Machine, ty: &TypeRef, text: &str) -> Option<Term> {
    typed(machine, ty, &parse(text)?)
}

/// `show` differs from the notation of Flick's values: it puts a comma
/// between the fields of a record, not a semicolon, and no parentheses
/// around a negative argument.
fn parse(text: &str) -> Option<Value> {
    let mut read = String::with_capacity(text.len());
    let mut open = Vec::new();
    let [mut string, mut escaped, mut negative] = [false; 3];
    let mut before = ' ';
    for c in text.chars() {
        if negative && !(c.is_ascii_alphanumeric() || matches!(c, '.' | '+' | '-')) {
            read.push(')');
            negative = false;
        }
        match c {
            _ if escaped => escaped = false,
            '\\' if string => escaped = true,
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

/// A refusal has a type of the library around the machine's own reason.
pub fn refusal(machine: &Machine, text: &str) -> Option<(String, Option<Term>)> {
    let value = parse(text)?;
    let why = value.as_constructor()?;
    match &why.args[..] {
        [] => Some((why.name.clone(), None)),
        [reason] => {
            let reason = typed(machine, &machine.reason, reason)?;
            Some((why.name.clone(), Some(reason)))
        }
        _ => None,
    }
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
        (IrType::Named { .. }, Value::Constructor(value)) => {
            let mut made = made(&machine.types, ty)?.into_iter();
            let (con, types) = made.find(|(con, _)| con.name == value.name)?;
            Some(Term::Con(con, all(&types, &value.args)?))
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
