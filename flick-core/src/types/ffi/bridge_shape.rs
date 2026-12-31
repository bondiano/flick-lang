//! The part of a foreign signature that the bridge to Effect converts, and
//! the bytes a host outside the runtime has in an array of its own.

use flick_ir::Shape;

use crate::types::Checker;
use crate::types::lang::Lang;
use crate::types::ty::{Stage, Type, fun_stage};

/// Past this depth a type counts as data: deep enough for any signature of std.
const MAX_DEPTH: usize = 8;

/// Where the walk over a type is.
#[derive(Clone, Copy)]
pub(super) struct Walk {
    depth: usize,
    /// Whether the function is one of the runtime, which takes `Bytes` and
    /// ranges as they are.
    trusted: bool,
}

impl Walk {
    pub(super) fn new(trusted: bool) -> Self {
        Self { depth: 0, trusted }
    }

    fn deeper(self) -> Self {
        Self {
            depth: self.depth + 1,
            ..self
        }
    }
}

/// `inner` in `wrap`, or data when there is nothing in it to convert.
fn around(inner: Shape, wrap: fn(Box<Shape>) -> Shape) -> Shape {
    if inner.is_data() {
        inner
    } else {
        wrap(Box::new(inner))
    }
}

impl Checker<'_> {
    /// The shapes of the first `arity` parameters; a type variable that an
    /// `Api` or a `Group` beside it also has is the record of handlers they need.
    pub(super) fn param_shapes(&self, params: &[Type], arity: usize, walk: Walk) -> Vec<Shape> {
        let hidden = |param: &Type| {
            let Type::Var(var) = self.whnf_captured(param).0 else {
                return false;
            };
            params.iter().any(|other| {
                let other = self.whnf_captured(other).0;
                let (head, args) = other.spine();
                matches!(head, Type::Con { module, name } if (module == "HttpApi" && (name == "Api" || name == "Group")) || (module == "Rpc" && name == "Group"))
                    && args
                        .iter()
                        .any(|arg| matches!(arg, Type::Var(w) if *w == var))
            })
        };
        params
            .iter()
            .take(arity)
            .map(|param| {
                if hidden(param) {
                    Shape::Handlers
                } else if let Some(writes) = self.lent_bytes(param).filter(|_| !walk.trusted) {
                    Shape::Lent { writes }
                } else {
                    self.shape(param, walk)
                }
            })
            .collect()
    }

    /// The part of `ty` the bridge to Effect converts, from the signature.
    pub(super) fn shape(&self, ty: &Type, walk: Walk) -> Shape {
        if walk.depth > MAX_DEPTH {
            return Shape::Data;
        }
        let ty = self.whnf_captured(ty).0;
        match &ty {
            Type::Forall { body, .. } => self.shape(body, walk.deeper()),
            Type::Fun { .. } => self.fun_shape(ty.clone(), walk),
            Type::Tuple(items) => {
                let shapes: Vec<Shape> = items
                    .iter()
                    .map(|item| self.shape(item, walk.deeper()))
                    .collect();
                if shapes.iter().all(Shape::is_data) {
                    Shape::Data
                } else {
                    Shape::Tuple(shapes)
                }
            }
            Type::Record(row) => {
                let fields: Vec<(String, Shape)> = row
                    .entries
                    .iter()
                    .map(|(name, field)| (name.to_string(), self.shape(field, walk.deeper())))
                    .collect();
                if fields.iter().all(|(_, field)| field.is_data()) {
                    Shape::Data
                } else {
                    Shape::Record(fields)
                }
            }
            _ => self.named_shape(&ty, walk),
        }
    }

    /// The pure arrows of `ty` up to and including the first runtime one.
    fn fun_shape(&self, ty: Type, walk: Walk) -> Shape {
        let mut args = Vec::new();
        let mut rest = ty;
        while let Type::Fun {
            param,
            effects,
            stage,
            result,
            ..
        } = self.whnf_captured(&rest).0
        {
            args.push(self.shape(&param, walk.deeper()));
            if fun_stage(effects.as_deref(), stage) != Stage::Pure {
                return Shape::Fun {
                    args,
                    result: Box::new(self.shape(&result, walk.deeper())),
                    runtime: true,
                    sync: effects.as_deref().is_some_and(|e| e.sync),
                };
            }
            rest = *result;
        }
        let result = self.shape(&rest, walk.deeper());
        if result.is_data() && args.iter().all(Shape::is_data) {
            return Shape::Data;
        }
        Shape::Fun {
            args,
            result: Box::new(result),
            runtime: false,
            sync: false,
        }
    }

    /// An `Eff`, a type the language names, or data.
    fn named_shape(&self, ty: &Type, walk: Walk) -> Shape {
        if let Some((_, _, value)) = self.known_eff_parts(ty) {
            return Shape::Eff(Box::new(self.shape(&value, walk.deeper())));
        }
        let (head, args) = ty.spine();
        let inner = |item: &Type| self.shape(item, walk.deeper());
        match args[..] {
            _ if head.is_lang(Lang::Layer) => Shape::Layer,
            _ if matches!(head, Type::Con { module, name } if module == "Fiber" && name == "Fiber") => {
                Shape::Fiber
            }
            _ if matches!(head, Type::Con { module, name } if module == "Duration" && name == "Duration") => {
                Shape::Duration
            }
            _ if matches!(head, Type::Con { module, name } if module == "Schedule" && name == "Schedule") => {
                Shape::Schedule
            }
            _ if matches!(head, Type::Con { module, name } if module == "Chunk.Core" && (name == "Chunk" || name == "NonEmptyChunk")) => {
                Shape::Chunk
            }
            _ if matches!(head, Type::Con { module, name } if module == "HashMap" && name == "HashMap") => {
                Shape::HashMap
            }
            _ if matches!(head, Type::Con { module, name } if module == "HashSet" && name == "HashSet") => {
                Shape::HashSet
            }
            _ if head.is_lang(Lang::Schema) => Shape::Schema,
            _ if head.is_lang(Lang::PureCodec) || head.is_lang(Lang::Codec) => Shape::Codec,
            _ if head.is_lang(Lang::Exit) => Shape::Exit,
            _ if head.is_lang(Lang::Failure) => Shape::Failure,
            _ if head.is_lang(Lang::Bytes) && !walk.trusted => Shape::Bytes,
            // a `FuncRef` is the function it refers to
            [f] if head.is_lang(Lang::FuncRef) => self.shape(f, walk),
            [item] if head.is_lang(Lang::List) => around(inner(item), Shape::List),
            [item] if head.is_lang(Lang::Option) => Shape::Option(Box::new(inner(item))),
            [error, success] if head.is_lang(Lang::Result) => {
                let (error, success) = (inner(error), inner(success));
                Shape::Result(Box::new(error), Box::new(success))
            }
            _ => Shape::Data,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::Ownership;
    use crate::types::unify::test_checker::with_checker;
    use crate::types::{Form, Kind, TypeDef};

    #[test]
    fn productive_alias_chains_preserve_nested_eff_bridge_shapes() {
        with_checker(|checker| {
            for index in 0..=200 {
                let body = if index == 0 {
                    Type::Var("a".into())
                } else {
                    Type::app(
                        Type::con("Probe", &format!("Chain{}", index - 1)),
                        Type::Var("a".into()),
                    )
                };
                checker.env.define_type(
                    &format!("Chain{index}"),
                    TypeDef {
                        kind: Kind::arrow(Kind::Type, Kind::Type),
                        form: Form::Alias {
                            params: vec!["a".into()],
                            body,
                            opaque: false,
                        },
                        variance: Vec::new(),
                        native: None,
                        stores: false,
                        waits: Vec::new(),
                        ownership: Ownership::Unrestricted,
                        capabilities: Vec::new(),
                    },
                );
            }
            let task = |value| {
                Type::apps(
                    Type::lang(Lang::Eff),
                    [Type::empty_row(), Type::empty_row(), value],
                )
            };
            let wrapped = |value| Type::app(Type::con("Probe", "Chain200"), value);
            assert_eq!(
                checker.shape(&wrapped(task(Type::lang(Lang::Int))), Walk::new(true)),
                Shape::Eff(Box::new(Shape::Data)),
                "epsilon aliases do not turn a task into data"
            );
            assert_eq!(
                checker.shape(&task(wrapped(task(Type::lang(Lang::Int)))), Walk::new(true)),
                Shape::Eff(Box::new(Shape::Eff(Box::new(Shape::Data)))),
                "the result mapper must convert the next host Effect into a native task"
            );
            assert_eq!(
                checker.shape(&wrapped(Type::lang(Lang::Int)), Walk::new(true)),
                Shape::Data
            );
            checker.env.define_type(
                "Loop",
                TypeDef {
                    kind: Kind::arrow(Kind::Type, Kind::Type),
                    form: Form::Alias {
                        params: vec!["a".into()],
                        opaque: false,
                        body: Type::app(
                            Type::con("Probe", "Loop"),
                            Type::app(Type::lang(Lang::List), Type::Var("a".into())),
                        ),
                    },
                    variance: Vec::new(),
                    native: None,
                    stores: false,
                    waits: Vec::new(),
                    ownership: Ownership::Unrestricted,
                    capabilities: Vec::new(),
                },
            );
            assert_eq!(
                checker.shape(
                    &Type::app(Type::con("Probe", "Loop"), Type::lang(Lang::Int)),
                    Walk::new(true)
                ),
                Shape::Data,
                "an unproductive epsilon cycle does not acquire a task representation"
            );
        });
    }

    #[test]
    fn productive_alias_chains_keep_their_effect_bridge_shape() {
        with_checker(|checker| {
            let mut body = Type::apps(
                Type::lang(Lang::Eff),
                [Type::empty_row(), Type::empty_row(), Type::lang(Lang::Int)],
            );
            for index in 0..200 {
                let name = format!("Chain{index}");
                checker.env.define_type(
                    &name,
                    TypeDef {
                        kind: Kind::Type,
                        form: Form::Alias {
                            params: Vec::new(),
                            body,
                            opaque: true,
                        },
                        variance: Vec::new(),
                        native: None,
                        stores: false,
                        waits: Vec::new(),
                        ownership: Ownership::Unrestricted,
                        capabilities: Vec::new(),
                    },
                );
                body = Type::con("Probe", &name);
            }
            assert_eq!(
                checker.shape(&body, Walk::new(true)),
                Shape::Eff(Box::new(Shape::Data))
            );
        });
    }
}
