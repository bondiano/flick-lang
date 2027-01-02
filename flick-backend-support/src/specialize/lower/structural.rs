//! The methods of a known record or tuple instance as code over its fields.

use std::borrow::Cow;
use std::mem;

use flick_ir::{
    Arith, Arm, BinOp, Constructor, Dict, Expr, ExprKind, IrType, Lit, Num, Param, Pat, Rep, Span,
    Stage, Stmt, TypeInterner, TypeRef,
};

use super::super::index::ProgramIndex;
use super::super::types::CanonicalDict;
use super::LowerCtx;

/// More than any chain of aliases has.
const MOST_ALIASES: usize = 1 << 10;

/// An operand taken apart: a local with the instance of its type, or the
/// parts of a record or tuple, with the labels of a record.
enum Shape {
    Leaf {
        name: String,
        ty: TypeRef,
        dict: Dict,
    },
    Group {
        labels: Option<Vec<String>>,
        parts: Vec<Shape>,
    },
}

impl Shape {
    fn leaves(self, into: &mut Vec<(String, TypeRef, Dict)>) {
        match self {
            Shape::Leaf { name, ty, dict } => into.push((name, ty, dict)),
            Shape::Group { parts, .. } => parts.into_iter().for_each(|part| part.leaves(into)),
        }
    }
}

/// The fields of a structural instance of `class`, where the equality behind
/// an `Ord` or a `Hash` is the equality of the fields.
fn field_dicts<'a>(dict: &'a Dict, class: &str) -> Option<Cow<'a, [Dict]>> {
    match dict {
        Dict::Structural { class: own, fields } if own == class => Some(Cow::Borrowed(fields)),
        Dict::Super { dict, class: own } if own == class => match &**dict {
            Dict::Structural { fields, .. } => {
                let project = |field: &Dict| Dict::Super {
                    dict: Box::new(field.clone()),
                    class: class.to_owned(),
                };
                Some(Cow::Owned(fields.iter().map(project).collect()))
            }
            _ => None,
        },
        _ => None,
    }
}

/// Names the parts of one operand.
struct Operand<'a, 'p> {
    class: &'a str,
    side: &'static str,
    binders: Vec<(String, TypeRef)>,
    index: &'a ProgramIndex<'p>,
    types: &'a mut TypeInterner,
}

impl Operand<'_, '_> {
    /// What `ty` stands for when it is an opaque alias. Its own module uses
    /// the instance of the record or tuple, but the type keeps the name.
    fn unaliased(&mut self, ty: &TypeRef) -> TypeRef {
        let mut ty = ty.clone();
        // a cycle of aliases has no meaning, and ends here too
        for _ in 0..MOST_ALIASES {
            let IrType::Named { module, name, args } = &*ty else {
                break;
            };
            let decl = self.index.type_decl(module, name);
            let Some((decl, body)) = decl.and_then(|decl| Some((decl, decl.alias.as_ref()?)))
            else {
                break;
            };
            let params = decl.params.iter().map(String::as_str);
            let with: Vec<_> = params.zip(args).collect();
            ty = body.substitute(&with, self.types);
        }
        ty
    }

    /// The pattern that binds the parts of a value of type `ty`, through the
    /// records and tuples inside it.
    fn bind(&mut self, dict: &Dict, ty: &TypeRef) -> (Pat, Shape) {
        if let Some(fields) = field_dicts(dict, self.class) {
            match &*self.unaliased(ty) {
                IrType::Tuple(items) if items.len() == fields.len() => {
                    let bound = fields.iter().zip(items).map(|(d, t)| self.bind(d, t));
                    let (items, parts) = bound.unzip();
                    let labels = None;
                    return (Pat::Tuple(items), Shape::Group { labels, parts });
                }
                IrType::Record { fields: row, tail }
                    if tail.is_none() && row.len() == fields.len() =>
                {
                    let bound = fields.iter().zip(row).map(|(d, (_, t))| self.bind(d, t));
                    let (items, parts): (Vec<Pat>, _) = bound.unzip();
                    let labels: Vec<String> = row.iter().map(|(label, _)| label.clone()).collect();
                    let items = labels.iter().cloned().zip(items).collect();
                    let labels = Some(labels);
                    return (Pat::Record(items), Shape::Group { labels, parts });
                }
                _ => {}
            }
        }
        let name = format!("{}{}", self.side, self.binders.len());
        self.binders.push((name.clone(), ty.clone()));
        let leaf = Shape::Leaf {
            name: name.clone(),
            ty: ty.clone(),
            dict: dict.clone(),
        };
        (Pat::Bind(name), leaf)
    }
}

impl Operand<'_, '_> {
    /// The parameter that takes the operand apart; none when it has no parts.
    fn param(mut self, dict: &Dict, ty: &TypeRef) -> Option<(Param, Shape)> {
        let (pat, shape) = self.bind(dict, ty);
        // the method on the whole would be this one again
        let Shape::Group { .. } = shape else {
            return None;
        };
        let param = Param {
            pat,
            stage: Stage::Pure,
            ty: Some(ty.clone()),
            binder_types: self.binders,
        };
        Some((param, shape))
    }
}

/// The function that takes its parameters whole and then apart. A closure for
/// the first of two has one value to keep, and no work to do for it.
fn taken_apart_inside(params: Vec<Param>, body: Expr) -> ExprKind {
    let (span, ty) = (body.span, body.ty.clone());
    let at = |kind, ty| Expr::with_ty(kind, span, ty);
    let (params, parts) = (params.into_iter().zip(["$a", "$b"]))
        .map(|(param, name)| {
            let whole = Param {
                pat: Pat::Bind(name.to_owned()),
                stage: param.stage,
                binder_types: (param.ty.iter())
                    .map(|ty| (name.to_owned(), ty.clone()))
                    .collect(),
                ty: param.ty.clone(),
            };
            let part = Stmt::Let {
                pat: param.pat,
                binder_types: param.binder_types,
                value: at(ExprKind::Local(name.to_owned()), param.ty),
            };
            (whole, part)
        })
        .unzip();
    let body = Box::new(at(ExprKind::Block(parts, Box::new(body)), ty));
    ExprKind::Lambda { params, body }
}

struct Builder<'a> {
    span: Span,
    method: &'a str,
    /// The type the method returns.
    result: TypeRef,
    types: &'a mut TypeInterner,
}

impl Builder<'_> {
    fn at(&self, kind: ExprKind, ty: &TypeRef) -> Expr {
        Expr::with_ty(kind, self.span, Some(ty.clone()))
    }

    fn result(&self, kind: ExprKind) -> Expr {
        self.at(kind, &self.result)
    }

    fn binary(&self, op: BinOp, left: Expr, right: Expr) -> Expr {
        self.result(ExprKind::Binary(op, Box::new(left), Box::new(right)))
    }

    /// The method of `dict` at `ty`, applied to the locals `names`.
    fn call(&mut self, dict: Dict, ty: &TypeRef, names: &[String]) -> Expr {
        let mut types = vec![self.result.clone()];
        for _ in names {
            let last = types[types.len() - 1].clone();
            types.push(self.types.fun(ty.clone(), Stage::Pure, last));
        }
        let method = ExprKind::Method {
            dict,
            name: self.method.to_owned(),
            type_args: Vec::new(),
        };
        let mut call = self.at(method, &types.pop().expect("the type of the method"));
        for (name, after) in names.iter().zip(types.iter().rev()) {
            let app = ExprKind::App {
                func: Box::new(call),
                arg: Box::new(self.at(ExprKind::Local(name.clone()), ty)),
                stage: Stage::Pure,
                arg_first: false,
            };
            call = self.at(app, after);
        }
        call
    }

    /// The calls of the method on each pair of parts.
    fn pairs(&mut self, left: Shape, right: Shape) -> Vec<Expr> {
        let (mut lefts, mut rights) = (Vec::new(), Vec::new());
        left.leaves(&mut lefts);
        right.leaves(&mut rights);
        let pairs = lefts.into_iter().zip(rights);
        pairs
            .map(|((left, ty, dict), (right, _, _))| self.call(dict, &ty, &[left, right]))
            .collect()
    }

    fn equal(&mut self, left: Shape, right: Shape) -> Option<Expr> {
        let pairs = self.pairs(left, right).into_iter();
        pairs.reduce(|all, next| self.binary(BinOp::And, all, next))
    }

    /// The order of the first parts that differ.
    fn compare(&mut self, left: Shape, right: Shape) -> Option<Expr> {
        let pairs = self.pairs(left, right).into_iter().rev();
        pairs.reduce(|rest, first| {
            let order = |name: &str| Constructor {
                module: "Prelude".into(),
                ty: "Ordering".into(),
                name: name.into(),
                arity: 0,
                rep: Rep::Tagged,
                dicts: 0,
                fields: Vec::new(),
                type_args: Vec::new(),
            };
            let arm = |name, body| Arm {
                pat: Pat::Con(order(name), Vec::new()),
                binder_types: Vec::new(),
                guard: None,
                body,
            };
            let same = |name| arm(name, self.result(ExprKind::Con(order(name))));
            let arms = vec![arm("EQ", rest), same("LT"), same("GT")];
            self.result(ExprKind::Match(Box::new(first), arms))
        })
    }

    fn hash(&mut self, shape: Shape) -> Expr {
        let parts = match shape {
            Shape::Leaf { name, ty, dict } => return self.call(dict, &ty, &[name]),
            Shape::Group { parts, .. } => parts,
        };
        let start = self.result(ExprKind::Lit(Lit::Int(11)));
        parts.into_iter().fold(start, |seen, part| {
            let factor = self.result(ExprKind::Lit(Lit::Int(31)));
            let seen = self.binary(BinOp::Arith(Arith::Mul, Num::Int), seen, factor);
            let part = self.hash(part);
            self.binary(BinOp::Arith(Arith::Add, Num::Int), seen, part)
        })
    }

    fn show(&mut self, shape: Shape) -> Expr {
        let (labels, parts) = match shape {
            Shape::Leaf { name, ty, dict } => return self.call(dict, &ty, &[name]),
            Shape::Group { labels, parts } => (labels, parts),
        };
        let (open, close) = if labels.is_some() {
            ("{ ", " }")
        } else {
            ("(", ")")
        };
        let mut labels = labels.into_iter().flatten();
        let mut lead = open.to_owned();
        let mut text: Option<Expr> = None;
        for part in parts {
            if let Some(label) = labels.next() {
                lead.push_str(&label);
                lead.push_str(" = ");
            }
            text = Some(self.append(text, mem::take(&mut lead)));
            let part = self.show(part);
            text = text.map(|text| self.binary(BinOp::Concat, text, part));
            lead.push_str(", ");
        }
        if text.is_none() {
            return self.append(None, lead + close);
        }
        self.append(text, close.to_owned())
    }

    fn append(&self, text: Option<Expr>, more: String) -> Expr {
        let more = self.result(ExprKind::Lit(Lit::String(more)));
        match text {
            Some(text) => self.binary(BinOp::Concat, text, more),
            None => more,
        }
    }
}

impl LowerCtx<'_, '_> {
    /// The method `method` of `dict` at type `ty` as a function, when `dict`
    /// is the known instance of a record or tuple: no other code has its
    /// body, and a backend without runtime dictionaries cannot call it.
    pub(super) fn structural_method(
        &mut self,
        dict: &Dict,
        method: &str,
        ty: Option<&TypeRef>,
        span: Span,
    ) -> Option<Expr> {
        let class = match method {
            "eq" => "Eq",
            _ if !self.spec.config.uniform_cells => return None,
            "compare" => "Ord",
            "hash" => "Hash",
            "show" => "Show",
            _ => return None,
        };
        field_dicts(dict, class)?;
        CanonicalDict::from_static_with(dict, &self.spec.index)?;
        let ty = ty?;
        let (params, result) = ty.fun_stages();
        let (&(value, _), result) = (params.first()?, TypeRef::new(result.clone()));
        let mut operand = |side| {
            let operand = Operand {
                class,
                side,
                binders: Vec::new(),
                index: &self.spec.index,
                types: &mut self.spec.interner,
            };
            operand.param(dict, value)
        };
        let (left, left_shape) = operand("$a")?;
        let right = match method {
            "hash" | "show" => None,
            _ => Some(operand("$b")?),
        };
        let mut build = Builder {
            span,
            method,
            result,
            types: &mut self.spec.interner,
        };
        let (params, body) = match right {
            Some((right, right_shape)) => {
                let body = if method == "eq" {
                    build.equal(left_shape, right_shape)
                } else {
                    build.compare(left_shape, right_shape)
                };
                (vec![left, right], body?)
            }
            None if method == "hash" => (vec![left], build.hash(left_shape)),
            None => (vec![left], build.show(left_shape)),
        };
        let lambda = if self.spec.config.uniform_cells {
            taken_apart_inside(params, body)
        } else {
            let body = Box::new(body);
            ExprKind::Lambda { params, body }
        };
        Some(Expr::with_ty(lambda, span, Some(ty.clone())))
    }
}
