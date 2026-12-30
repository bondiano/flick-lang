//! What a search gives a machine: every event and every completion, with each
//! value that their fields may have.

use std::slice::from_ref;

use flick_ir::{IrType, Lit, TypeInterner, TypeRef};
use flick_spec::{Channel, Con, Machine, Place, Term};

use crate::spec::Domain;

/// More values than this are not tried for one type or one input.
const MOST: usize = 1_000;

/// The inputs of a search, and what is known of their values.
#[derive(Debug, Clone, Default)]
pub struct Inputs {
    pub all: Vec<(Channel, Term)>,
    /// The fields whose values the spec gives.
    pub given: Vec<Given>,
    /// The fields with no values to try, as `Append.count`. Their inputs are
    /// not among `all`.
    pub missing: Vec<String>,
}

/// The values that a spec gives for a field.
#[derive(Debug, Clone)]
pub struct Given {
    /// As `Append.count`.
    pub field: String,
    pub values: Vec<Term>,
    /// Whether the type of the field has no other value.
    pub complete: bool,
}

/// Every input that the spec's domains and the types give. The order is that
/// of the declarations and of the values in a domain.
pub fn inputs(machine: &Machine, domains: &[Domain]) -> Inputs {
    let mut found = Inputs::default();
    for (channel, ty) in [
        (Channel::Event, &machine.event),
        (Channel::Completion, &machine.completion),
    ] {
        for (con, fields) in made(machine, ty).unwrap_or_default() {
            let missing = found.missing.len();
            let values: Vec<_> = (fields.iter())
                .map(|field| found.values(machine, domains, &con.name, field))
                .collect();
            if found.missing.len() > missing {
                continue;
            }
            match products(values) {
                Some(all) => {
                    let inputs = all.into_iter().map(|fields| Term::Con(con.clone(), fields));
                    found.all.extend(inputs.map(|input| (channel, input)));
                }
                None => found.missing.push(con.name),
            }
        }
    }
    found
}

impl Inputs {
    /// The values of one field of the constructor `input`: a record whose
    /// fields the spec may give one by one, or all of a type.
    fn values(
        &mut self,
        machine: &Machine,
        domains: &[Domain],
        input: &str,
        ty: &TypeRef,
    ) -> Vec<Term> {
        let IrType::Record { fields, tail: None } = &**ty else {
            return all(machine, ty, &mut Vec::new()).unwrap_or_else(|| {
                self.missing.push(input.to_owned());
                Vec::new()
            });
        };
        let mut values = Vec::new();
        for (label, ty) in fields {
            let whole = all(machine, ty, &mut Vec::new());
            let given = (domains.iter()).find(|d| d.input == input && d.field == *label);
            let name = format!("{input}.{label}");
            values.push(match (given, whole) {
                (Some(given), whole) => {
                    let mut values: Vec<Term> = Vec::new();
                    for value in &given.values {
                        if !values.contains(value) {
                            values.push(value.clone());
                        }
                    }
                    let complete =
                        whole.is_some_and(|whole| whole.iter().all(|value| values.contains(value)));
                    self.given.push(Given {
                        field: name,
                        values: values.clone(),
                        complete,
                    });
                    values
                }
                (None, Some(whole)) => whole,
                (None, None) => {
                    self.missing.push(name);
                    Vec::new()
                }
            });
        }
        records(fields, values).unwrap_or_else(|| {
            self.missing.push(input.to_owned());
            Vec::new()
        })
    }
}

/// The constructors of a type with the types of their fields. None where the
/// type has no constructors to list, or one that proves something of its type.
fn made(machine: &Machine, ty: &TypeRef) -> Option<Vec<(Con, Vec<TypeRef>)>> {
    let IrType::Named { module, name, args } = &**ty else {
        return None;
    };
    let (_, declared) =
        (machine.types.iter()).find(|(home, decl)| home == module && decl.name == *name)?;
    if declared.alias.is_some() || declared.params.len() != args.len() {
        return None;
    }
    let params: Vec<_> = declared
        .params
        .iter()
        .map(String::as_str)
        .zip(args)
        .collect();
    let mut interner = TypeInterner::default();
    (declared.constructors.iter())
        .map(|made| {
            let plain = made.existentials.is_empty()
                && made.constraints.is_empty()
                && (made.type_params.is_empty() || made.type_params == declared.params);
            let con = Con {
                module: module.clone(),
                ty: name.clone(),
                name: made.name.clone(),
                at: Place::default(),
            };
            let fields = made.fields.iter();
            plain.then(|| {
                let fields = fields.map(|field| field.substitute(&params, &mut interner));
                (con, fields.collect())
            })
        })
        .collect()
}

/// Every value of a type, or none where they have no end or are too many.
/// `within` are the types that this one is a part of.
///
/// A type may hide its constructors to keep a promise about its values. They
/// are listed all the same: a search that finds nothing wrong with more
/// values than there are is still right.
fn all(machine: &Machine, ty: &TypeRef, within: &mut Vec<TypeRef>) -> Option<Vec<Term>> {
    match &**ty {
        IrType::Named { module, name, .. } if module == "Prelude" && name == "Bool" => {
            Some([false, true].map(Term::bool).into())
        }
        IrType::Named { module, name, .. } if module == "Prelude" && name == "Unit" => {
            Some(vec![Term::Lit(Lit::Unit)])
        }
        IrType::Tuple(items) if items.is_empty() => Some(vec![Term::Lit(Lit::Unit)]),
        IrType::Tuple(items) => {
            let values: Option<Vec<_>> = items
                .iter()
                .map(|item| all(machine, item, within))
                .collect();
            Some(products(values?)?.into_iter().map(Term::Tuple).collect())
        }
        IrType::Record { fields, tail: None } => {
            let values: Option<Vec<_>> = fields
                .iter()
                .map(|(_, field)| all(machine, field, within))
                .collect();
            records(fields, values?)
        }
        IrType::Named { .. } if !within.contains(ty) => {
            let made = made(machine, ty).filter(|made| !made.is_empty())?;
            within.push(ty.clone());
            let mut found = Vec::new();
            for (con, fields) in made {
                let values: Option<Vec<_>> = fields
                    .iter()
                    .map(|field| all(machine, field, within))
                    .collect();
                let of = products(values?)?;
                found.extend(of.into_iter().map(|fields| Term::Con(con.clone(), fields)));
            }
            within.pop();
            (found.len() <= MOST).then_some(found)
        }
        _ => None,
    }
}

/// The records with one value for each field of the type.
fn records(fields: &[(String, TypeRef)], values: Vec<Vec<Term>>) -> Option<Vec<Term>> {
    let labels = || fields.iter().map(|(label, _)| label.clone());
    let all = products(values)?.into_iter();
    Some(
        all.map(|one| Term::record(labels().zip(one).collect()))
            .collect(),
    )
}

/// Every way to take one of each, the last changing first. None when they
/// are too many.
fn products(values: Vec<Vec<Term>>) -> Option<Vec<Vec<Term>>> {
    let count = (values.iter()).try_fold(1_usize, |n, values| n.checked_mul(values.len()))?;
    if count > MOST {
        return None;
    }
    let one = vec![Vec::with_capacity(values.len())];
    Some(values.into_iter().fold(one, |begun, values| {
        let with = |begun: &Vec<Term>, value: &Term| [&begun[..], from_ref(value)].concat();
        (begun.iter())
            .flat_map(|begun| values.iter().map(move |value| with(begun, value)))
            .collect()
    }))
}
