//! `deriving C1, C2 via Strategy`: derives instances for a single-constructor
//! `unboxed` wrapper by transporting each class method through a representation-
//! compatible strategy type with an in-scope unique instance.
//!
//! Safety guarantees:
//! - Peels the target (>= 1 visible `unboxed` step) and strategy (>= 0 visible
//!   `unboxed` steps, expanding transparent aliases only) until their underlying
//!   types are identically equal, never coercing beneath any nominal constructor.
//! - Rejects `opaque` wrappers across modules, non-opaque wrappers whose
//!   constructor is not exported, `refined type` sealed constructors (`$`),
//!   `@native when` types, multi-field / multi-constructor / GADT / existential
//!   wrappers.
//! - Enforces method-level role safety: accepts positions independent of the
//!   class parameter, exact occurrences of the class parameter, arrows
//!   (preserving stage and captures), tuples, closed immutable records,
//!   transparent aliases, and pure Prelude `Option` / `Result`; rejects all
//!   other nominal type constructors `G ... a ...` and higher-kinded variables
//!   `f a` with `FLICK-C013`.

mod check;
mod transport;
mod wrappers;

use std::collections::HashSet;

use super::capability::{capability_class, sealed_capability};
use super::declare::Declared;
use super::matching::{Match, Subst};
use super::{Dict, NUMERIC_CLASSES, RECORD_CLASSES, split, which};
use crate::diagnostics::codes;
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::Checker;
use crate::types::convert::{Free, TyVar, is_type};
use crate::types::env::{Form, Instance};
use crate::types::kinds::Kind;
use crate::types::lang::{self, Lang};
use crate::types::ty::{Binder, Stage, Type};
use crate::types::typing::Constructor;

/// A `deriving ... via Strategy` clause waiting for all instances to be
/// declared before checking representation compatibility, strategy resolution,
/// and method transport.
#[derive(Debug, Clone)]
pub(super) struct ViaPending {
    pub target: Type,
    pub strategy: Type,
    pub class_module: String,
    pub class_name: String,
}

/// Direction of wrapper coercion between the target type `T` and strategy `S`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ViaDirection {
    /// Convert a value of target type `T` to strategy type `S`.
    ToStrategy,
    /// Convert a value of strategy type `S` to target type `T`.
    FromStrategy,
}

impl ViaDirection {
    #[must_use]
    pub fn flip(self) -> Self {
        match self {
            Self::ToStrategy => Self::FromStrategy,
            Self::FromStrategy => Self::ToStrategy,
        }
    }
}

/// Structural transport plan for one position of a class method's signature.
#[derive(Debug, Clone)]
pub enum ViaTransport {
    /// Position does not mention the class parameter: pass unchanged.
    Identity,
    /// Exact class parameter position: unwrap and rewrap wrapper constructors.
    Coerce(ViaDirection),
    /// Arrow `P ->{stage} R`: wrap with a lambda preserving `stage`.
    Fun {
        stage: Stage,
        param: Box<ViaTransport>,
        result: Box<ViaTransport>,
    },
    /// Tuple `(t0, t1, ...)`: transport each element.
    Tuple(Vec<ViaTransport>),
    /// Closed immutable record `{ l0 : t0; ... }` in canonical label order.
    Record(Vec<(String, ViaTransport)>),
    /// Pure Prelude `Option`: map `Some` payload.
    Option {
        none: Constructor,
        some: Constructor,
        inner: Box<ViaTransport>,
    },
    /// Pure Prelude `Result`: map `Err` and `Ok` payloads.
    Result {
        err_ctor: Constructor,
        ok_ctor: Constructor,
        err: Box<ViaTransport>,
        ok: Box<ViaTransport>,
    },
}

/// Checked transport plan for one method of a `via`-derived instance.
#[derive(Debug, Clone)]
pub struct ViaMethod {
    pub name: String,
    /// Method-own runtime dictionary parameter names (for constraints independent of the class parameter).
    pub own_dicts: Vec<String>,
    pub transport: ViaTransport,
}

/// Compiler-internal lowering metadata for a `deriving ... via ...` instance.
#[derive(Debug, Clone)]
pub struct ViaInstance {
    /// Resolved strategy dictionary `C Strategy`.
    pub strategy_dict: Dict,
    /// Unboxed constructors peeled from Target (`T -> U`), outermost first (`len >= 1`).
    pub target_ctors: Vec<Constructor>,
    /// Unboxed constructors peeled from Strategy (`S -> U`), outermost first (`len >= 0`).
    pub strategy_ctors: Vec<Constructor>,
    /// Methods synthesized for the derived instance dictionary.
    pub methods: Vec<ViaMethod>,
}

impl<'n> Checker<'_> {
    /// Declares instances from a `deriving C1, C2 via Strategy` clause.
    #[allow(clippy::too_many_lines)]
    pub(super) fn derive_via(
        &mut self,
        decl: &'n Node,
        clause: &Node,
        name: &str,
        params: &[Binder],
    ) -> Vec<Declared<'n>> {
        let span = self.span(clause);
        if let Some(args) = clause.nodes().find(|n| n.kind == K::DerivingArgs) {
            self.error(
                codes::C013,
                self.span(args),
                "`deriving ... via` does not take derive arguments `{ ... }`".to_owned(),
            );
            return Vec::new();
        }
        let Some(via_tok) = clause.child_tokens().find(|t| t.kind == K::ViaKw) else {
            return Vec::new();
        };
        let Some(strategy_node) = clause
            .nodes()
            .find(|n| n.range().0 >= via_tok.end && is_type(n.kind))
        else {
            return Vec::new();
        };
        let mark = self.cx.tyvars.len();
        let reported = self.diagnostics.len();
        for p in params {
            self.cx.tyvars.push(TyVar {
                name: p.name.clone(),
                ty: Type::Var(p.name.clone()),
                kind: p.kind.clone(),
            });
        }
        let strategy = self.ty(strategy_node, &Kind::Type, Free::Reject);
        self.cx.tyvars.truncate(mark);
        let strategy = self.default_kinds(&self.zonk(&strategy));
        if self.diagnostics.len() > reported || strategy == Type::Error {
            return Vec::new();
        }

        let module = self.env.module.clone();
        let target = Type::apps(
            Type::con(&module, name),
            params.iter().map(|p| Type::Var(p.name.clone())),
        );
        let tokens: Vec<_> = clause
            .child_tokens()
            .take_while(|t| t.kind != K::ViaKw)
            .filter(|t| t.kind != K::DerivingKw)
            .collect();
        let mut out = Vec::new();
        for path in tokens.split(|t| t.kind == K::Comma) {
            let parts: Vec<&str> = path
                .iter()
                .filter(|t| t.kind != K::Dot)
                .map(|t| t.text(self.text))
                .collect();
            let Some((&last, qualifier)) = parts.split_last() else {
                continue;
            };
            let found = self.find_type(clause, &qualifier.join("."), last);
            if let (Some((class_module, _)), Some(token)) = (&found, path.last()) {
                self.typing.type_names.insert(
                    (token.start, token.end),
                    (class_module.clone(), last.to_owned()),
                );
            }
            let Some((class_module, def)) = found else {
                continue;
            };
            let Form::Class {
                params: class_params,
                param_ownership,
                ..
            } = &def.form
            else {
                let shown = self.show(&strategy);
                self.error(
                    codes::C013,
                    span,
                    format!("cannot derive `{last}` via `{shown}`: `{last}` is not a class"),
                );
                continue;
            };
            if self.reject_sealed_via(&class_module, last, span) {
                continue;
            }
            if class_params.len() != 1 {
                let shown = self.show(&strategy);
                self.error(
                    codes::C013,
                    span,
                    format!(
                        "cannot derive `{last}` via `{shown}`: `deriving ... via` supports single-parameter classes"
                    ),
                );
                continue;
            }
            let single_type_param = matches!(
                &def.kind,
                Kind::Arrow(param, result)
                    if **param == Kind::Type && **result == Kind::Constraint
            );
            if !single_type_param {
                let shown = self.show(&strategy);
                self.error(
                    codes::C013,
                    span,
                    format!(
                        "cannot derive `{last}` via `{shown}`: class `{last}` parameter must have kind `Type`"
                    ),
                );
                continue;
            }
            let mut vars = params.to_vec();
            super::ownership::apply_class_param_ownership(&mut vars, param_ownership, &[&target]);
            let context = self.via_context(&class_module, last, &strategy, &vars);
            let head = Type::app(Type::con(&class_module, last), target.clone());
            let shown = self.show_exact(&head);
            let taken = self
                .env
                .own_instances()
                .any(|i| i.module == self.env.module && i.name == shown);
            let instance = Instance {
                implicit: false,
                module: module.clone(),
                name: if taken {
                    self.show_qualified(&head)
                } else {
                    shown
                },
                vars,
                context,
                head,
            };
            if self.admit(&instance, span) {
                out.push(Declared {
                    decl,
                    span,
                    instance,
                    fields: None,
                    generic: None,
                    enumerates: None,
                    via: Some(ViaPending {
                        target: target.clone(),
                        strategy: strategy.clone(),
                        class_module,
                        class_name: last.to_owned(),
                    }),
                });
            }
        }
        out
    }

    /// Rejects sealed or compiler-owned classes before arity checks so they
    /// report `FLICK-C012` consistently with handwritten `instance` declarations.
    fn reject_sealed_via(&mut self, class_module: &str, class_name: &str, span: Span) -> bool {
        if lang::is(Lang::Enum, class_module, class_name) {
            self.error(
                codes::C012,
                span,
                "`Enum` is the compiler's: each enum, an `untagged type` of literals, has its instance, and a program declares none".to_owned(),
            );
            return true;
        }
        if lang::is(Lang::CallSite, class_module, class_name) {
            self.error(
                codes::C012,
                span,
                "`CallSite` is the compiler's: each use gets the place of its caller's, or its own, and a program declares no instance".to_owned(),
            );
            return true;
        }
        if which(&RECORD_CLASSES, class_module, class_name).is_some() {
            self.error(
                codes::C012,
                span,
                format!(
                    "`{class_name}` is a row primitive: the compiler solves it, and a program cannot declare instances of it"
                ),
            );
            return true;
        }
        if Self::is_ownership_class(class_module, class_name).is_some() {
            self.error(
                codes::C012,
                span,
                format!(
                    "`{class_name}` is compiler-derived and sealed: declare `affine type` or `linear type` on the type instead"
                ),
            );
            return true;
        }
        if capability_class(class_module, class_name).is_some() {
            self.error(codes::C012, span, sealed_capability(class_name));
            return true;
        }
        if which(&NUMERIC_CLASSES, class_module, class_name).is_some()
            && self.env.module != lang::item(Lang::Numeric).module
        {
            self.error(
                codes::C012,
                span,
                format!(
                    "`{class_name}` is closed: the module `Numeric` has every instance of it, for the built-in numeric types"
                ),
            );
            return true;
        }
        if lang::is(Lang::Iterable, class_module, class_name)
            && self.env.module != lang::item(Lang::Instances).module
        {
            self.error(
                codes::C012,
                span,
                "`Iterable` is closed: `for` iterates a `List` or a `Seq` as it is, and the module `Instances` has the instances for them".to_owned(),
            );
            return true;
        }
        false
    }

    /// Infers minimal context constraints for a parameterized `deriving C via S`
    /// instance from an already-known unique strategy instance (or `[C a]` when
    /// `S` is a bare type parameter `a`). Ground targets always have an empty
    /// context.
    fn via_context(
        &mut self,
        class_module: &str,
        class_name: &str,
        strategy: &Type,
        vars: &[Binder],
    ) -> Vec<Type> {
        if vars.is_empty() {
            return Vec::new();
        }
        let var_names: HashSet<&str> = vars.iter().map(|v| v.name.as_str()).collect();
        if let Type::Var(v) = strategy
            && var_names.contains(v.as_str())
        {
            return vec![Type::app(
                Type::con(class_module, class_name),
                strategy.clone(),
            )];
        }
        let canon_strategy = self.canon(strategy);
        let args = [canon_strategy];
        let candidates: Vec<Instance> = self
            .env
            .instances()
            .filter(|inst| {
                split(&inst.head).is_some_and(|((m, n), _)| m == class_module && n == class_name)
            })
            .cloned()
            .collect();
        let signs = self.class_variances(class_module, class_name, 1);
        let mut matched: Option<(&Instance, Subst)> = None;
        for inst in &candidates {
            let mut subst = Subst::new();
            match self
                .match_head_variance_with_signs(&signs, &inst.vars, &inst.head, &args, &mut subst)
            {
                Match::Yes => {
                    if matched.is_some() {
                        return Vec::new();
                    }
                    matched = Some((inst, subst));
                }
                Match::Unknown => return Vec::new(),
                Match::No => {}
            }
        }
        let Some((inst, subst)) = matched else {
            return Vec::new();
        };
        let mut context = Vec::new();
        for c in &inst.context {
            let sub = self.canon(&c.substitute(&subst));
            if sub.contains(&mut |t| matches!(t, Type::Var(v) if var_names.contains(v.as_str())))
                && !context.contains(&sub)
            {
                context.push(sub);
            }
        }
        context
    }
}
