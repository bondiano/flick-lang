//! `try … with` as a handler of effects: `| E.op p… -> h` is the arm for an
//! operation, `| return p -> h` the arm for the value of the body. The class
//! of the operation says what the arm is: a `tail` arm is the value of the
//! operation, an `abort` arm the value of the handler, and a `control` arm
//! the value of the handler with the rest of the body as `resume`, a
//! function of the handler's region, which therefore stays in the arm.

use std::slice::from_ref;

use super::Checker;
use super::env::{Form, Found};
use super::gadt::branch::{dict_local, field_given};
use super::lang::{self, Lang};
use super::patterns::{Ctor, Pat, is_pattern};
use super::regions::Scope;
use super::services::{OpClass, Operation};
use super::ty::{Effects, ParamName, Row, Type, capture_label};
use super::typing::Ref;
use crate::diagnostics::codes;
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::Elem;
use crate::types::Elided;

/// An effect a handler has arms for.
pub struct Handled {
    /// `M.E`, its label in a row.
    pub label: Elem,
    /// `E ā`, its entry in a row, the parameters as the arms see them.
    pub entry: Type,
    /// The number of parameters of the effect.
    params: usize,
    operations: Vec<Operation>,
    /// The operations with an arm without a guard.
    pub covered: Vec<String>,
}

impl Handled {
    /// Whether every operation has an arm without a guard: then the effect
    /// leaves the row of the body.
    pub fn complete(&self) -> bool {
        self.operations
            .iter()
            .all(|o| self.covered.contains(&o.name))
    }

    /// The row of this effect alone.
    pub fn row(&self) -> Type {
        Type::Row(Row::closed(vec![(self.label.clone(), self.entry.clone())]))
    }
}

/// The pattern of an arm.
pub fn arm_pattern(arm: &Node) -> Option<&Node> {
    arm.nodes().find(|n| is_pattern(n.kind))
}

/// Flattens top-level `OrPat` and `ParenPat` wrappers into individual
/// alternatives.
pub fn or_alternatives(pattern: &Node) -> Vec<&Node> {
    fn collect<'n>(node: &'n Node, out: &mut Vec<&'n Node>) {
        match node.kind {
            K::OrPat => {
                for child in node.nodes().filter(|n| is_pattern(n.kind)) {
                    collect(child, out);
                }
            }
            K::ParenPat => {
                if let Some(inner) = node.nodes().find(|n| is_pattern(n.kind)) {
                    collect(inner, out);
                } else {
                    out.push(node);
                }
            }
            _ => out.push(node),
        }
    }
    let mut out = Vec::new();
    collect(pattern, &mut out);
    out
}

/// Peels outer `ParenPat` and `AsPat` wrappers, returning `(inner, aliases)`
/// with alias `VarPat` nodes ordered inner-to-outer.
pub fn unwrap_as_outer(mut pattern: &Node) -> (&Node, Vec<&Node>) {
    let mut aliases = Vec::new();
    loop {
        match pattern.kind {
            K::ParenPat => {
                let Some(inner) = pattern.nodes().find(|n| is_pattern(n.kind)) else {
                    break;
                };
                pattern = inner;
            }
            K::AsPat => {
                let mut kids = pattern.nodes().filter(|n| is_pattern(n.kind));
                let Some(inner) = kids.next() else {
                    break;
                };
                if let Some(alias) = kids.next() {
                    aliases.push(alias);
                }
                pattern = inner;
            }
            _ => break,
        }
    }
    aliases.reverse();
    (pattern, aliases)
}

/// Unwraps surrounding `ParenPat` wrappers.
pub fn unwrap_paren_pattern(mut pattern: &Node) -> &Node {
    while pattern.kind == K::ParenPat {
        let Some(inner) = pattern.nodes().find(|n| is_pattern(n.kind)) else {
            break;
        };
        pattern = inner;
    }
    pattern
}

/// `p` of `Fail.fail p`, in an arm of a `try` the same as `p`: `Fail` has its
/// own row and no handler of its own.
// shortcut: an arm of a `match` takes this form too, where it can only fail to match its type; upgrade when an arm knows what it belongs to.
pub fn failed_pattern<'n>(pattern: &'n Node, text: &str) -> Option<&'n Node> {
    let pattern = unwrap_paren_pattern(pattern);
    if pattern.kind != K::ConPat {
        return None;
    }
    let path: String = pattern
        .child_tokens()
        .filter(|t| matches!(t.kind, K::Con | K::Ident | K::Dot))
        .map(|t| t.text(text))
        .collect();
    let mut args = pattern.nodes().filter(|n| is_pattern(n.kind));
    match (path.as_str(), args.next(), args.next()) {
        ("Fail.fail", Some(argument), None) => Some(argument),
        _ => None,
    }
}

/// `E.op` or `M.E.op` of a pattern naming an operation: a path whose last
/// segment is a name, which no constructor has.
pub fn operation_path(pattern: &Node, text: &str) -> Option<(String, String)> {
    let pattern = unwrap_paren_pattern(pattern);
    if pattern.kind != K::ConPat || failed_pattern(pattern, text).is_some() {
        return None;
    }
    let segments: Vec<_> = pattern
        .child_tokens()
        .filter(|t| matches!(t.kind, K::Con | K::Ident))
        .collect();
    let (last, qualifier) = segments.split_last()?;
    if last.kind != K::Ident || qualifier.is_empty() {
        return None;
    }
    let qualifier = qualifier
        .iter()
        .map(|t| t.text(text))
        .collect::<Vec<_>>()
        .join(".");
    Some((qualifier, last.text(text).to_owned()))
}

impl Checker<'_> {
    /// Whether `arms` are those of a handler of effects: one of them is for
    /// an operation or for the value of the body.
    pub fn handles_effects(&self, arms: &[&Node]) -> bool {
        arms.iter().any(|arm| {
            arm.has_token(K::ReturnKw)
                || arm_pattern(arm).is_some_and(|p| operation_path(p, self.text).is_some())
        })
    }

    /// The effect and the operation `qualifier.name` of an arm, the effect
    /// joined to `handled` when it is new; `None` after a diagnostic.
    pub fn handled_operation(
        &mut self,
        handled: &mut Vec<Handled>,
        (qualifier, name, span): (&str, &str, Span),
    ) -> Option<(usize, Operation)> {
        let effect = match self.env.find_type(qualifier) {
            Found::Entity(e) => self
                .env
                .type_def(&e.module, &e.name)
                .cloned()
                .map(|d| (e, d)),
            Found::Unknown => return None,
            Found::Missing => None,
        };
        let Some((entity, def)) = effect else {
            self.error(
                codes::T001,
                span,
                format!("`{qualifier}` is no effect in scope"),
            );
            return None;
        };
        let Form::Service {
            params, operations, ..
        } = def.form
        else {
            self.error(
                codes::T001,
                span,
                format!("`{qualifier}.{name}` names no operation: `{qualifier}` is not an effect"),
            );
            return None;
        };
        let label = format!("{}.{}", entity.module, entity.name);
        let Some(op) = operations.iter().find(|o| o.name == name).cloned() else {
            self.error(
                codes::T001,
                span,
                format!("effect `{qualifier}` has no operation `{name}`"),
            );
            return None;
        };
        let stages = self.arrow_stages(&op.ty);
        self.record_name(
            span,
            Ref::Operation {
                service: label.clone(),
                name: name.to_owned(),
                stages,
            },
        );
        let index = if let Some(i) = handled.iter().position(|h| h.label == label) {
            i
        } else {
            let args: Vec<Type> = (0..params.len()).map(|_| self.fresh()).collect();
            handled.push(Handled {
                entry: Type::apps(Type::con(&entity.module, &entity.name), args),
                label: Elem::Named(label),
                params: params.len(),
                operations,
                covered: Vec::new(),
            });
            handled.len() - 1
        };
        Some((index, op))
    }

    /// `| E.op p… [when g] -> h` of the handler whose value is `result`, with
    /// `resume` of the region `region` for a `control` arm; whether it
    /// covers the operation: it has no guard and matches every argument.
    #[allow(clippy::too_many_lines)]
    pub(in crate::types) fn operation_arm(
        &mut self,
        arm: &Node,
        handled: &Handled,
        op: &Operation,
        result: &Type,
        region: Option<&Type>,
        live_obligations: &[super::ownership::LiveObligation],
    ) -> bool {
        let mark = self.cx.locals.len();
        let frame = self.enter_arm();
        let (vars, constraints, body) = match &op.ty {
            Type::Forall {
                vars,
                constraints,
                body,
            } => (&vars[..], &constraints[..], (**body).clone()),
            other => (&[][..], &[][..], other.clone()),
        };
        // the effect's parameters are those of its entry; the operation's own
        // variables are any type: rigid in the arm
        let args = handled.entry.spine().1;
        let subst: Vec<(String, Type)> = vars
            .iter()
            .enumerate()
            .map(|(i, v)| {
                let ty = if let Some(arg) = args.get(i).filter(|_| i < handled.params) {
                    (*arg).clone()
                } else {
                    let s = self.store.skolem(&v.name);
                    self.classes.givens.extend(
                        super::classes::ownership::binder_implicit_constraints(
                            from_ref(v),
                            from_ref(&s),
                        ),
                    );
                    s
                };
                (v.name.clone(), ty)
            })
            .collect();
        let pattern = arm_pattern(arm);
        let start = pattern.map_or(arm.range().0, |p| p.range().0);
        for (i, c) in constraints.iter().enumerate() {
            let given = field_given(&dict_local(start, i), c.substitute(&subst));
            self.classes.givens.push(given);
        }
        // the parameters up to the first runtime arrow, as the operation is called
        let mut params = Vec::new();
        let mut own = Vec::new();
        let mut value = body.substitute(&subst);
        while let Type::Fun {
            param,
            effects,
            result,
            ..
        } = value
        {
            params.push(*param);
            value = *result;
            if let Some(effects) = effects {
                own.push(effects.services);
                break;
            }
        }
        let args: Vec<&Node> = pattern.map_or_else(Vec::new, |p| {
            p.nodes().filter(|n| is_pattern(n.kind)).collect()
        });
        if args.len() != params.len() {
            let span = pattern.map_or_else(|| self.span(arm), |p| self.span(p));
            self.error(
                codes::T018,
                span,
                format!(
                    "operation `{}` takes {} argument(s) before it runs, but the arm matches {}",
                    op.name,
                    params.len(),
                    args.len()
                ),
            );
        }
        let pats: Vec<Pat> = args
            .iter()
            .zip(&params)
            .map(|(arg, ty)| self.bind_pattern(arg, ty))
            .collect();
        let mut guarded = false;
        for child in arm.nodes() {
            match child.kind {
                K::Guard => {
                    guarded = true;
                    if let Some(condition) = child.nodes().next() {
                        self.check(condition, &Type::lang(super::lang::Lang::Bool));
                    }
                }
                K::Block => match op.class {
                    OpClass::Tail => self.tail_arm_body(child, &value, &own),
                    OpClass::Abort => {
                        self.ownership_abort_arm(live_obligations, self.span(arm));
                        self.check(child, result);
                    }
                    OpClass::Control => {
                        let resume = self.resume_type(&value, result, region);
                        let resume_idx = self.cx.locals.len();
                        self.push_local("resume", child.range().0, resume);
                        self.ownership_enter_resume(resume_idx, live_obligations.to_vec());
                        self.check(child, result);
                        self.ownership_leave_resume(self.span(arm));
                    }
                },
                _ => {}
            }
        }
        self.leave_arm(frame);
        self.ownership_leave_locals(mark, self.span(arm));
        self.cx.locals.truncate(mark);
        // it covers the operation when it takes every value of its arguments
        let covers = !guarded
            && pats.len() == params.len()
            && self.covers_all(&Pat::Ctor(Ctor::Tuple(pats.len()), pats));
        if let Some(pattern) = pattern {
            let entry = (op.class, constraints.len(), covers);
            self.typing.handled.insert(pattern.range(), entry);
        }
        covers
    }

    /// The body of a `tail` arm of an operation that declares the rows `own`;
    /// inside another `tail` arm, that arm's limit holds too.
    fn tail_arm_body(&mut self, body: &Node, value: &Type, own: &[Type]) {
        let allowed = self
            .cx
            .stage
            .tail_arm
            .clone()
            .unwrap_or_else(|| own.to_vec());
        let outer = self.cx.stage.tail_arm.replace(allowed);
        self.check(body, value);
        self.cx.stage.tail_arm = outer;
    }

    /// A call in a `tail` arm needs `needs`: the arm runs on the stack of a
    /// caller that may be Sync, so nothing it calls suspends, but through
    /// what the operation declares or a handler inside the arm catches.
    pub(in crate::types) fn check_tail_call(&mut self, needs: &Type, allowed: &[Type], span: Span) {
        let needs = self.store.normalize(needs);
        let allowed: Vec<_> = allowed.iter().map(|r| self.store.normalize(r)).collect();
        let reason = needs.entries.iter().find_map(|(label, entry)| {
            if allowed.iter().any(|row| row.get(label).is_some()) {
                return None;
            }
            if let Type::Con { module, name } = entry.spine().0
                && lang::is(Lang::Async, module, name)
            {
                return Some(format!("it needs `{name}`"));
            }
            let (effect, op) = self.control_operation(entry)?;
            Some(format!(
                "effect `{effect}` has the `control` operation `{op}`"
            ))
        });
        let reason = reason.or_else(|| {
            let rigid = needs.tails.iter().find(|tail| {
                !matches!(tail, Type::Meta(_) | Type::Error)
                    && !allowed.iter().any(|row| row.tails.contains(*tail))
            })?;
            Some(format!(
                "the row `{}` may hold such an effect",
                self.show(rigid)
            ))
        });
        if let Some(reason) = reason {
            self.error(
                codes::E018,
                span,
                format!(
                    "a `tail` arm may not suspend, and this call may: {reason}; declare it in the row of the operation, or make the operation `control`"
                ),
            );
        }
    }

    /// The type of `resume` in a `control` arm: the rest of the body, under
    /// this handler, needs what the handler needs, and holds its region.
    fn resume_type(&self, value: &Type, result: &Type, region: Option<&Type>) -> Type {
        let resume = Type::Fun {
            param_name: ParamName::none(),
            param: Box::new(value.clone()),
            effects: Some(Box::new(Effects {
                direct: self.direct_row(&self.cx.stage.services, &self.cx.stage.errors),
                ..Effects::new_in(
                    self.cx.stage.services.clone(),
                    self.cx.stage.errors.clone(),
                    &self.sync_services,
                )
            })),
            stage: super::ty::ArrowStage::Pure,
            result: Box::new(result.clone()),
        };
        match region {
            Some(h) => Type::Captured {
                ty: Box::new(resume),
                captures: Box::new(Type::Row(Row {
                    entries: capture_label(h)
                        .map(|l| (l, h.clone()))
                        .into_iter()
                        .collect(),
                    tail: None,
                    ..Row::default()
                })),
                value: false,
                elided: Elided::default(),
            },
            None => resume,
        }
    }

    /// An arm for an operation not found, after its diagnostic: what it
    /// binds is unknown.
    pub fn unknown_operation_arm(&mut self, arm: &Node, result: &Type) {
        let mark = self.cx.locals.len();
        if let Some(pattern) = arm_pattern(arm) {
            for arg in pattern.nodes().filter(|n| is_pattern(n.kind)) {
                self.bind_pattern(arg, &Type::Error);
            }
        }
        for child in arm.nodes() {
            match child.kind {
                K::Guard => {
                    if let Some(condition) = child.nodes().next() {
                        self.check(condition, &Type::lang(super::lang::Lang::Bool));
                    }
                }
                K::Block => self.check(child, result),
                _ => {}
            }
        }
        self.cx.locals.truncate(mark);
    }

    /// The region of `resume` in the `control` arms of the handler `node`,
    /// when it has any: a skolem one level deeper, nested like a `scope`
    /// but owning nothing at run time.
    pub fn enter_resume(
        &mut self,
        node: &Node,
        span: Span,
        operations: &[Option<(usize, Operation)>],
    ) -> Option<Type> {
        if !operations
            .iter()
            .flatten()
            .any(|(_, op)| op.class == OpClass::Control)
        {
            return None;
        }
        self.store.level += 1;
        let region = self.store.skolem("resume");
        let Type::Skolem(id) = region else {
            unreachable!("a skolem")
        };
        self.cx.regions.scopes.push(Scope {
            region: id,
            span,
            node: node.range(),
            #[cfg(feature = "ide")]
            name: None,
            outer: self.cx.stage.services.clone(),
            parent: self.cx.regions.nest.last().copied(),
            handler: true,
        });
        self.cx.regions.nest.push(self.cx.regions.scopes.len() - 1);
        Some(region)
    }

    /// After the arms: `resume` stays in them, so nothing of its region
    /// is in the value of the handler (G002).
    pub fn leave_resume(&mut self, ty: &Type, node: &Node) {
        self.cx.regions.nest.pop();
        self.store.level -= 1;
        self.grow();
        if let Err(skolem) = self.store.leave(ty) {
            let shown = self.show(ty);
            let head = format!("the value of this handler has type `{shown}`");
            self.region_escape(skolem, &head, self.span(node));
        }
    }
}
