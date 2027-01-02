//! The types of a machine as a proof knows them.

use flick_ir::{IrType, TypeDecl};

use crate::logic::contract::{LangTypes, PrimHint};
use crate::logic::{Data, DataDecl, TUPLES, Ty};

pub type Key = (String, String);

/// How a value of a type is taken apart.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Shape {
    Int,
    Bool,
    Record(Vec<(String, Shape)>),
    Tuple(Vec<Shape>),
    Data(Key, Vec<Shape>),
    /// The parameter of a declaration.
    Of(String),
    /// A type that a proof does not look into, as a text or a list: whatever
    /// it proves holds of each value.
    Opaque(String),
}

impl Shape {
    pub fn ty(&self) -> Ty {
        let data = |module: &str, name: &str, args: Vec<Ty>| Ty::Data {
            module: module.into(),
            name: name.into(),
            args,
        };
        let all = |shapes: &[Self]| shapes.iter().map(Self::ty).collect();
        match self {
            Self::Int => Ty::Int,
            Self::Bool => Ty::Bool,
            Self::Record(fields) => {
                let fields = fields.iter().map(|(_, shape)| shape.ty());
                data(TUPLES, "Tuple", fields.collect())
            }
            Self::Tuple(items) => data(TUPLES, "Tuple", all(items)),
            Self::Data((module, name), args) => data(module, name, all(args)),
            Self::Of(name) => Ty::Rigid(name.clone()),
            Self::Opaque(name) => Ty::Rigid(format!("${name}")),
        }
    }
}

/// A constructor with the shapes of its fields.
pub type Made = (String, Vec<Shape>);

pub struct Shapes<'m> {
    types: &'m [(String, TypeDecl)],
    /// Types that no source declares.
    own: Vec<(Key, Vec<Made>)>,
    lang: LangTypes,
}

impl<'m> Shapes<'m> {
    pub const fn new(types: &'m [(String, TypeDecl)], lang: LangTypes) -> Self {
        Self {
            types,
            own: Vec::new(),
            lang,
        }
    }

    pub const fn lang(&self) -> &LangTypes {
        &self.lang
    }

    /// Adds a type with these constructors.
    pub fn declare(&mut self, key: Key, made: Vec<Made>) -> Shape {
        self.own.push((key.clone(), made));
        Shape::Data(key, Vec::new())
    }

    fn declared(&self, module: &str, name: &str) -> Option<&'m TypeDecl> {
        let mut all = self.types.iter();
        let (_, decl) = all.find(|(of, decl)| of == module && decl.name == name)?;
        let plain = decl.constructors.iter().all(|made| {
            made.constraints.is_empty()
                && made.existentials.is_empty()
                && made.result_args.is_none()
        });
        let is_open = decl.alias.is_none() && !decl.error && !decl.constructors.is_empty();
        (is_open && plain).then_some(decl)
    }

    /// Whether a value of this type may hold another one of it.
    fn is_recursive(&self, key: (&str, &str)) -> bool {
        let fields = |module: &str, name: &str| {
            let decl = self.declared(module, name).into_iter();
            decl.flat_map(|decl| decl.constructors.iter().flat_map(|made| &made.fields))
        };
        let mut waiting: Vec<&IrType> = fields(key.0, key.1).map(|ty| &**ty).collect();
        let mut seen: Vec<(&str, &str)> = Vec::new();
        while let Some(ty) = waiting.pop() {
            match ty {
                IrType::Named { module, name, args } => {
                    if (module.as_str(), name.as_str()) == key {
                        return true;
                    }
                    waiting.extend(args.iter().map(|ty| &**ty));
                    if !seen.contains(&(module, name)) {
                        seen.push((module, name));
                        waiting.extend(fields(module, name).map(|ty| &**ty));
                    }
                }
                IrType::Tuple(items) => waiting.extend(items.iter().map(|ty| &**ty)),
                IrType::Record { fields, .. } => {
                    waiting.extend(fields.iter().map(|(_, ty)| &**ty));
                }
                _ => {}
            }
        }
        false
    }

    pub fn of(&self, ty: &IrType) -> Shape {
        match ty {
            IrType::Named { module, name, args } => match self.lang.classify(module, name) {
                PrimHint::Int => Shape::Int,
                PrimHint::Bool => Shape::Bool,
                _ if self.declared(module, name).is_some()
                    && !self.is_recursive((module, name)) =>
                {
                    let args = args.iter().map(|ty| self.of(ty)).collect();
                    Shape::Data((module.clone(), name.clone()), args)
                }
                _ => Shape::Opaque(name.clone()),
            },
            IrType::Var(name) => Shape::Of(name.clone()),
            IrType::Tuple(items) => Shape::Tuple(items.iter().map(|ty| self.of(ty)).collect()),
            IrType::Record { fields, tail: None } => {
                let fields = fields.iter();
                Shape::Record(
                    fields
                        .map(|(label, ty)| (label.clone(), self.of(ty)))
                        .collect(),
                )
            }
            _ => Shape::Opaque("a function".into()),
        }
    }

    /// The constructors of a type applied to `args`.
    pub fn constructors(&self, key: &Key, args: &[Shape]) -> Vec<Made> {
        if let Some((_, made)) = self.own.iter().find(|(own, _)| own == key) {
            return made.clone();
        }
        let Some(decl) = self.declared(&key.0, &key.1) else {
            return Vec::new();
        };
        let made = decl.constructors.iter().map(|made| {
            // a constructor has names of its own for the parameters
            let fields = made.fields.iter();
            let fields = fields.map(|ty| self.of(ty).given(&made.type_params, args));
            (made.name.clone(), fields.collect())
        });
        made.collect()
    }

    /// The declarations of the types that values of these shapes hold.
    pub fn data<'s>(&self, shapes: impl IntoIterator<Item = &'s Shape>) -> Data {
        let mut data = Data::new();
        for shape in shapes {
            self.add(shape, &mut data);
        }
        data
    }

    fn add(&self, shape: &Shape, data: &mut Data) {
        match shape {
            Shape::Int | Shape::Bool | Shape::Of(_) | Shape::Opaque(_) => {}
            Shape::Record(fields) => fields.iter().for_each(|(_, one)| self.add(one, data)),
            Shape::Tuple(items) => items.iter().for_each(|one| self.add(one, data)),
            Shape::Data(key, args) => {
                for one in args {
                    self.add(one, data);
                }
                if data.get(key).is_some() {
                    return;
                }
                let params: Vec<String> = match self.declared(&key.0, &key.1) {
                    Some(decl) => decl.params.clone(),
                    None => Vec::new(),
                };
                let own: Vec<Shape> = params.iter().cloned().map(Shape::Of).collect();
                let made = self.constructors(key, &own);
                let constructors = made.iter().map(|(name, fields)| {
                    let fields = fields.iter().map(Shape::ty);
                    (name.clone(), fields.collect())
                });
                let decl = DataDecl {
                    params,
                    constructors: constructors.collect(),
                    recursive: false,
                };
                data.insert(key.clone(), decl);
                for field in made.iter().flat_map(|(_, fields)| fields) {
                    self.add(field, data);
                }
            }
        }
    }
}

impl Shape {
    /// The shape with `args` in the place of `params`.
    fn given(self, params: &[String], args: &[Shape]) -> Shape {
        let all = |shapes: Vec<Shape>| -> Vec<Shape> {
            let all = shapes.into_iter().map(|one| one.given(params, args));
            all.collect()
        };
        match self {
            Shape::Of(name) => {
                let at = params.iter().position(|param| *param == name);
                at.and_then(|at| args.get(at).cloned())
                    .unwrap_or(Shape::Of(name))
            }
            Shape::Record(fields) => {
                let fields = fields.into_iter();
                let fields = fields.map(|(label, one)| (label, one.given(params, args)));
                Shape::Record(fields.collect())
            }
            Shape::Tuple(items) => Shape::Tuple(all(items)),
            Shape::Data(key, of) => Shape::Data(key, all(of)),
            one => one,
        }
    }
}
