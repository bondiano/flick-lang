//! The data types that a contract reaches through other definitions and its
//! own function does not name, as the program declares them.

use flick_ir::{IrType, ItemKind, Module, Stage, TypeDecl, TypeRef};

use super::super::term::LangTypes;
use crate::logic::{Data, DataDecl, Program, TUPLES, Ty};

type Key = (String, String);

/// The declaration of the data type `name` of `module`, or why the domain has
/// none: it takes those whose constructors do no more than hold their fields.
pub fn declaration<'a>(module: Option<&'a Module>, name: &str) -> Result<&'a TypeDecl, String> {
    let none = || format!("`{name}` is outside the domain");
    let module = module.ok_or_else(none)?;
    let declared = |found: &&TypeDecl| found.name == name;
    let found = module.types.iter().find(declared).ok_or_else(none)?;
    let has = |what: &str| {
        Err(format!(
            "a helper uses `{name}`, which has a constructor {what}: outside the domain"
        ))
    };
    if found.alias.is_some() {
        return Err(format!(
            "a helper uses `{name}`, which is opaque: outside the domain"
        ));
    }
    if found.error || found.constructors.is_empty() {
        return Err(none());
    }
    for constructor in &found.constructors {
        if !constructor.constraints.is_empty() {
            return has("that holds a dictionary");
        }
        if !constructor.existentials.is_empty() {
            return has("that hides a type");
        }
        if constructor.result_args.is_some() {
            return has("with a result type of its own");
        }
    }
    let of_type = module.items.iter().filter(
        |item| matches!(&item.kind, ItemKind::Constructor(constructor) if constructor.ty == name),
    );
    if of_type.count() != found.constructors.len() {
        return has("with a field of an unknown type");
    }
    Ok(found)
}

/// Adds the data type `name` of `module` to `data`, with those that its fields
/// name, or says why the domain has none. A type that `data` has already stays
/// as it is there. It would be the same: the checker and the IR both read the
/// one scheme that a constructor has in a revision.
pub fn declare(
    module: &str,
    name: &str,
    data: &mut Data,
    program: &dyn Program,
    lang: &LangTypes,
) -> Result<(), String> {
    Declaring::new(data, program, lang, false).named_data(module, name)
}

/// As [`declare`], for `PureTotalV1`: a base type such as `String` is a data
/// type without constructors there.
#[cfg(not(slim))]
pub fn declare_v1(
    module: &str,
    name: &str,
    data: &mut Data,
    program: &dyn Program,
    lang: &LangTypes,
) -> Result<(), String> {
    Declaring::new(data, program, lang, true).named_data(module, name)
}

/// `ty` as a type of `PureTotalV1`, with the data types it names added to
/// `data`.
#[cfg(not(slim))]
pub fn declared_type(ty: &TypeRef, data: &mut Data, program: &dyn Program, lang: &LangTypes) -> Ty {
    Declaring::new(data, program, lang, true).ty(ty)
}

struct Declaring<'a> {
    data: &'a mut Data,
    program: &'a dyn Program,
    lang: &'a LangTypes,
    /// Whether a base type is data without constructors.
    bases: bool,
    /// The types whose fields are being read.
    reading: Vec<Key>,
}

impl<'a> Declaring<'a> {
    fn new(data: &'a mut Data, program: &'a dyn Program, lang: &'a LangTypes, bases: bool) -> Self {
        Self {
            data,
            program,
            lang,
            bases,
            reading: Vec::new(),
        }
    }

    fn named_data(&mut self, module: &str, name: &str) -> Result<(), String> {
        let key = (module.to_owned(), name.to_owned());
        if self.data.get(&key).is_none() {
            let found = self.program.data(module, name)?;
            self.add(&key, found);
        }
        Ok(())
    }

    fn add(&mut self, key: &Key, found: &TypeDecl) {
        if let Some(known) = self.data.get_mut(key) {
            known.recursive |= self.reading.contains(key);
            return;
        }
        let declared = DataDecl {
            params: found.params.clone(),
            constructors: Vec::new(),
            recursive: false,
        };
        self.data.insert(key.clone(), declared);
        self.reading.push(key.clone());
        let mut constructors = Vec::with_capacity(found.constructors.len());
        for constructor in &found.constructors {
            constructors.push((constructor.name.clone(), self.types(&constructor.fields)));
        }
        self.reading.pop();
        let declared = self.data.get_mut(key).expect("inserted above");
        declared.constructors = constructors;
    }

    fn types(&mut self, types: &[TypeRef]) -> Vec<Ty> {
        types.iter().map(|ty| self.ty(ty)).collect()
    }

    fn ty(&mut self, ty: &TypeRef) -> Ty {
        let refused = |why: &str| Ty::Refused(format!("{why} is outside the domain"));
        match &**ty {
            IrType::Var(name) => Ty::Rigid(name.clone()),
            IrType::Tuple(items) => Ty::Data {
                module: TUPLES.into(),
                name: "Tuple".into(),
                args: self.types(items),
            },
            IrType::Fun {
                param,
                stage: Stage::Pure,
                result,
            } => Ty::Fun(Box::new(self.ty(param)), Box::new(self.ty(result))),
            IrType::Fun { .. } => refused("a function with effects"),
            IrType::Record { .. } => refused("a record"),
            IrType::Named { module, name, args } => self.named(module, name, args),
            _ => refused("this type"),
        }
    }

    fn named(&mut self, module: &str, name: &str, args: &[TypeRef]) -> Ty {
        let is = |known: &Key| known.0 == module && known.1 == name;
        if is(&self.lang.int) {
            return Ty::Int;
        }
        if is(&self.lang.bool_) {
            return Ty::Bool;
        }
        let LangTypes {
            float,
            bigint,
            string,
            unit,
            widths,
            ..
        } = self.lang;
        let mut bases = [float, bigint, string, unit].into_iter().chain(widths);
        let args = if self.bases && bases.any(is) {
            let none = DataDecl {
                params: Vec::new(),
                constructors: Vec::new(),
                recursive: false,
            };
            (self.data).insert((module.to_owned(), name.to_owned()), none);
            Vec::new()
        } else if is(&self.lang.unit) {
            Vec::new()
        } else {
            let found = match self.program.data(module, name) {
                Ok(found) => found,
                Err(why) => return Ty::Refused(why),
            };
            let args = self.types(args);
            self.add(&(module.to_owned(), name.to_owned()), found);
            args
        };
        Ty::Data {
            module: module.to_owned(),
            name: name.to_owned(),
            args,
        }
    }
}
