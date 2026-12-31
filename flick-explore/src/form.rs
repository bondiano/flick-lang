//! What a person fills in to give a machine an input: the shape of each type
//! that the input holds, and the value read back from what was filled in.

use std::collections::{BTreeMap, BTreeSet};
use std::str::FromStr;

use flick_ir::{IrType, Lit, TypeRef};
use flick_spec::{Channel, Con, Machine, Term};
use serde::{Deserialize as _, Serialize};
use serde_json::Value;

use crate::explored::Explored;
use crate::inputs::{fits, made};

/// A type inside this many repeated names is taken for one that holds itself
/// with ever larger arguments, and nobody fills in a value of it.
const GROWN: usize = 8;

/// A type by its module and its name, without its arguments.
type Name = (String, String);

/// The types that forms name and that are still to be looked into, each with
/// the names of those around it.
#[derive(Default)]
struct Waiting {
    types: Vec<(TypeRef, Vec<Name>)>,
    known: BTreeSet<String>,
    around: Vec<Name>,
}

impl Waiting {
    /// Whether the type may be looked into, now or before.
    fn takes(&mut self, ty: &TypeRef) -> bool {
        let IrType::Named { module, name, .. } = &**ty else {
            return false;
        };
        let named = ty.to_string();
        if self.known.contains(&named) {
            return true;
        }
        let mut around = self.around.clone();
        around.push((module.clone(), name.clone()));
        let different: BTreeSet<&Name> = around.iter().collect();
        if around.len() - different.len() >= GROWN {
            return false;
        }
        self.known.insert(named);
        self.types.push((ty.clone(), around));
        true
    }
}

/// Numbers and texts come as text, a constructor as `{ "con", "fields" }`, a
/// record as an object, a tuple and a list as an array.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum Form {
    /// A whole number, with the least and the most of its type if it has them.
    Whole {
        #[serde(skip_serializing_if = "Option::is_none")]
        least: Option<String>,
        #[serde(skip_serializing_if = "Option::is_none")]
        most: Option<String>,
    },
    Number,
    Text,
    Truth,
    Nothing,
    List {
        of: Box<Form>,
    },
    Tuple {
        of: Vec<Form>,
    },
    Record {
        fields: Vec<Field>,
    },
    /// One of the constructors of a type, by its name in [`Forms::types`].
    Choice {
        ty: String,
    },
    /// Nobody can fill it in: the module of the type hides its constructors,
    /// no value of it can be written, or it holds itself without an end.
    Closed {
        ty: String,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Field {
    pub label: String,
    pub form: Form,
}

/// A constructor, with the forms of what it holds.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Made {
    pub name: String,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub fields: Vec<Form>,
}

/// The inputs of a machine, and the types that they hold.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
pub struct Forms {
    pub events: Vec<Made>,
    pub completions: Vec<Made>,
    pub types: BTreeMap<String, Vec<Made>>,
}

/// Why what was filled in is no value of the type, and where.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Unfit {
    /// The labels, the constructors and the places in a list or a tuple.
    pub at: Vec<String>,
    pub why: Why,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum Why {
    Missing,
    /// No number, or one with a fraction where the type has none.
    NoNumber,
    /// Less than the least or more than the most.
    OutOfRange,
    /// A constructor that the type does not have.
    NoSuch,
    /// Of a type whose values nobody can write.
    Closed,
    /// Something else than the type asks for.
    Other,
}

/// What reads the inputs of a model: its types, and which of them hide their
/// constructors from the code that would send one.
#[derive(Clone, Copy)]
pub struct Inputs<'m> {
    pub model: Explored<'m>,
    /// The machine that is the model, or a part of it.
    pub machine: &'m Machine,
    pub hides: &'m dyn Fn(&str, &str) -> bool,
}

impl<'m> Inputs<'m> {
    fn ty(self, channel: Channel) -> Option<&'m TypeRef> {
        let mut inputs = self.model.inputs().into_iter();
        inputs.find_map(|(of, ty)| (of == channel).then_some(ty))
    }

    pub fn forms(self) -> Forms {
        let mut forms = Forms::default();
        let mut waiting = Waiting::default();
        let mut made = |channel| {
            let ty = self.ty(channel);
            ty.map_or_else(Vec::new, |ty| self.made(ty, &mut waiting))
        };
        forms.events = made(Channel::Event);
        forms.completions = made(Channel::Completion);
        while let Some((ty, around)) = waiting.types.pop() {
            waiting.around = around;
            let made = self.made(&ty, &mut waiting);
            forms.types.insert(ty.to_string(), made);
        }
        forms
    }

    fn made(self, ty: &TypeRef, waiting: &mut Waiting) -> Vec<Made> {
        let made = made(self.model.types(), ty).unwrap_or_default();
        made.into_iter()
            .map(|(con, fields)| Made {
                fields: match fields {
                    Some(fields) => fields.iter().map(|ty| self.form(ty, waiting)).collect(),
                    None => vec![Form::Closed {
                        ty: con.name.clone(),
                    }],
                },
                name: con.name,
            })
            .collect()
    }

    fn form(self, ty: &TypeRef, waiting: &mut Waiting) -> Form {
        match &**ty {
            IrType::Named { module, name, args } if module == "Prelude" => {
                match (&**name, &args[..]) {
                    ("Float" | "Float32", _) => Form::Number,
                    ("String", _) => Form::Text,
                    ("Bool", _) => Form::Truth,
                    ("Unit", _) => Form::Nothing,
                    ("BigInt", _) => Form::Whole {
                        least: None,
                        most: None,
                    },
                    ("List", [of]) => Form::List {
                        of: Box::new(self.form(of, waiting)),
                    },
                    (name, _) => match range(name) {
                        Some((least, most)) => Form::Whole {
                            least: Some(least.to_string()),
                            most: Some(most.to_string()),
                        },
                        None => self.choice(ty, waiting),
                    },
                }
            }
            IrType::Named { module, name, .. } if !(self.hides)(module, name) => {
                self.choice(ty, waiting)
            }
            IrType::Tuple(items) if items.is_empty() => Form::Nothing,
            IrType::Tuple(items) => Form::Tuple {
                of: items.iter().map(|item| self.form(item, waiting)).collect(),
            },
            IrType::Record { fields, tail: None } => Form::Record {
                fields: (fields.iter())
                    .map(|(label, ty)| Field {
                        label: label.clone(),
                        form: self.form(ty, waiting),
                    })
                    .collect(),
            },
            _ => Form::Closed { ty: ty.to_string() },
        }
    }

    fn choice(self, ty: &TypeRef, waiting: &mut Waiting) -> Form {
        let some = made(self.model.types(), ty).is_some_and(|made| !made.is_empty());
        let named = ty.to_string();
        if some && waiting.takes(ty) {
            Form::Choice { ty: named }
        } else {
            Form::Closed { ty: named }
        }
    }

    /// The same for whoever may know all.
    pub(crate) fn open(self) -> Self {
        Inputs {
            hides: &|_, _| false,
            ..self
        }
    }

    /// The value as the code that sends inputs may know it: `_` stands for one
    /// of a type that hides its constructors.
    pub fn seen(self, value: &Term) -> Term {
        let all = |items: &[Term]| items.iter().map(|item| self.seen(item)).collect();
        match value {
            Term::Con(con, _) if (self.hides)(&con.module, &con.ty) => {
                let name = "_".to_owned();
                Term::Con(
                    Con {
                        name,
                        ..con.clone()
                    },
                    Vec::new(),
                )
            }
            Term::Con(con, held) => Term::Con(con.clone(), all(held)),
            Term::Tuple(items) => Term::Tuple(all(items)),
            Term::List(items) => Term::List(all(items)),
            Term::Record(fields) => {
                let fields = fields.iter();
                Term::Record(
                    fields
                        .map(|(label, value)| (label.clone(), self.seen(value)))
                        .collect(),
                )
            }
            value => value.clone(),
        }
    }

    /// The input that was filled in, or the `term` that a file has.
    pub fn read(self, channel: Channel, filled: &Value) -> Result<Term, Unfit> {
        let mut at = Vec::new();
        let read = self.ty(channel).ok_or(Why::NoSuch);
        let read = read.and_then(|ty| match filled.get("term") {
            Some(term) => Term::deserialize(term)
                .ok()
                .filter(|term| fits(self.model.types(), ty, term))
                .ok_or(Why::NoSuch),
            None => self.constructor(ty, filled, &mut at),
        });
        read.map_err(|why| Unfit { at, why })
    }

    /// `at` stays at the place of what is wrong.
    fn value(self, ty: &TypeRef, filled: &Value, at: &mut Vec<String>) -> Result<Term, Why> {
        match (&**ty, filled) {
            (_, Value::Null) if !is_unit(ty) => Err(Why::Missing),
            (IrType::Named { module, name, args }, _) if module == "Prelude" => {
                match (&**name, &args[..], filled) {
                    ("String", _, Value::String(text)) => Ok(Term::Lit(Lit::String(text.clone()))),
                    ("Bool", _, Value::Bool(value)) => Ok(Term::bool(*value)),
                    ("Unit", _, _) => Ok(Term::Lit(Lit::Unit)),
                    ("List", [of], Value::Array(items)) => {
                        let types = items.iter().map(|_| of);
                        self.all(types, items, at).map(Term::List)
                    }
                    ("String" | "Bool" | "List", ..) => Err(Why::Other),
                    (name, _, Value::String(digits)) if is_number(name) => {
                        number(name, digits.trim()).map(Term::Lit)
                    }
                    (name, ..) if is_number(name) => Err(Why::Other),
                    _ => self.constructor(ty, filled, at),
                }
            }
            (IrType::Named { module, name, .. }, _) if (self.hides)(module, name) => {
                Err(Why::Closed)
            }
            (IrType::Named { .. }, _) => self.constructor(ty, filled, at),
            (IrType::Tuple(items), _) if items.is_empty() => Ok(Term::Lit(Lit::Unit)),
            (IrType::Tuple(types), Value::Array(items)) if types.len() == items.len() => {
                self.all(types.iter(), items, at).map(Term::Tuple)
            }
            (IrType::Record { fields, tail: None }, Value::Object(given)) => {
                let mut read = Vec::new();
                for (label, ty) in fields {
                    at.push(label.clone());
                    let filled = given.get(label).unwrap_or(&Value::Null);
                    read.push((label.clone(), self.value(ty, filled, at)?));
                    at.pop();
                }
                Ok(Term::record(read))
            }
            (IrType::Tuple(_) | IrType::Record { tail: None, .. }, _) => Err(Why::Other),
            _ => Err(Why::Closed),
        }
    }

    fn all<'t>(
        self,
        types: impl Iterator<Item = &'t TypeRef>,
        items: &[Value],
        at: &mut Vec<String>,
    ) -> Result<Vec<Term>, Why> {
        let mut read = Vec::new();
        for (i, (ty, item)) in types.zip(items).enumerate() {
            at.push(i.to_string());
            read.push(self.value(ty, item, at)?);
            at.pop();
        }
        Ok(read)
    }

    fn constructor(self, ty: &TypeRef, filled: &Value, at: &mut Vec<String>) -> Result<Term, Why> {
        let name = filled.get("con").and_then(Value::as_str);
        let name = name.ok_or(Why::Missing)?;
        let made = made(self.model.types(), ty).ok_or(Why::Closed)?;
        let mut made = made.into_iter();
        let (con, types) = made.find(|(con, _)| con.name == name).ok_or(Why::NoSuch)?;
        let types = types.ok_or(Why::Closed)?;
        let fields = filled.get("fields").and_then(Value::as_array);
        let fields = fields.map_or(&[][..], Vec::as_slice);
        if fields.len() != types.len() {
            return Err(Why::Missing);
        }
        at.push(name.to_owned());
        // a constructor of one field has no other place to name
        let read = match (&types[..], fields) {
            ([ty], [field]) => vec![self.value(ty, field, at)?],
            _ => self.all(types.iter(), fields, at)?,
        };
        at.pop();
        Ok(Term::Con(con, read))
    }
}

fn is_unit(ty: &TypeRef) -> bool {
    match &**ty {
        IrType::Named { module, name, .. } => module == "Prelude" && name == "Unit",
        IrType::Tuple(items) => items.is_empty(),
        _ => false,
    }
}

fn is_number(name: &str) -> bool {
    matches!(name, "Float" | "Float32" | "BigInt") || range(name).is_some()
}

/// The least and the most of a whole number of `Prelude`.
fn range(name: &str) -> Option<(i128, i128)> {
    Some(match name {
        "Int" => (i32::MIN.into(), i32::MAX.into()),
        "Int8" => (i8::MIN.into(), i8::MAX.into()),
        "Int16" => (i16::MIN.into(), i16::MAX.into()),
        "Int64" => (i64::MIN.into(), i64::MAX.into()),
        "UInt8" => (0, u8::MAX.into()),
        "UInt16" => (0, u16::MAX.into()),
        "UInt32" => (0, u32::MAX.into()),
        "UInt64" => (0, u64::MAX.into()),
        _ => return None,
    })
}

fn number(name: &str, digits: &str) -> Result<Lit, Why> {
    if digits.is_empty() {
        return Err(Why::Missing);
    }
    // `inf` and `NaN` are no numbers that a source has
    let float = |digits: &str| f64::from_str(digits).ok().filter(|x| x.is_finite());
    let small = |digits: &str| f32::from_str(digits).ok().filter(|x| x.is_finite());
    let sign = digits.strip_prefix('-').unwrap_or(digits);
    let whole = !sign.is_empty() && sign.bytes().all(|b| b.is_ascii_digit());
    match name {
        "Float" => float(digits).map(Lit::Float).ok_or(Why::NoNumber),
        "Float32" => small(digits).map(Lit::Float32).ok_or(Why::NoNumber),
        _ if !whole => Err(Why::NoNumber),
        "BigInt" => {
            let plain = sign.trim_start_matches('0');
            let minus = if digits.len() > sign.len() { "-" } else { "" };
            Ok(Lit::BigInt(if plain.is_empty() {
                "0".to_owned()
            } else {
                format!("{minus}{plain}")
            }))
        }
        _ => fixed(name, digits).ok_or(Why::OutOfRange),
    }
}

/// None when the number is not one of the type.
fn fixed(name: &str, digits: &str) -> Option<Lit> {
    let value = i128::from_str(digits).ok()?;
    Some(match name {
        "Int" => Lit::Int(value.try_into().ok()?),
        "Int8" => Lit::Int8(value.try_into().ok()?),
        "Int16" => Lit::Int16(value.try_into().ok()?),
        "Int64" => Lit::Int64(value.try_into().ok()?),
        "UInt8" => Lit::UInt8(value.try_into().ok()?),
        "UInt16" => Lit::UInt16(value.try_into().ok()?),
        "UInt32" => Lit::UInt32(value.try_into().ok()?),
        "UInt64" => Lit::UInt64(value.try_into().ok()?),
        _ => return None,
    })
}
