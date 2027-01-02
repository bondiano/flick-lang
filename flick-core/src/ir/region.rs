//! One part of a function, taken out of checked IR with what its place gives
//! it, and another part put back there: `docs/formal/rewrites.md`.
//!
//! What a place gives is read on the way from the body of the function to the
//! place. Nothing of it comes from who proposes the replacement. Whether the
//! part may be replaced at all is decided by [`rewrite::admit`](admit).

use std::collections::BTreeMap;
use std::rc::Rc;
use std::slice;

use flick_backend_support::ownership::ModuleOwnershipPlan;
use flick_ir::{
    Expr, ExprKind, InstanceInfo, Item, ItemKind, Lit, Module, OwnershipSummary, ParamRetention,
    Pat, ResultOwnership, Stmt, TypeDecl, TypeRef,
};

use super::ProofLookup;
use super::identity::{
    ClosedCode, CodeMemberId, FactHash, ModuleIdentity, RewritePlace, RewriteScope, RewriteTerm,
};
use crate::logic::contract::{LangTypes, declaration, declared_type};
use crate::logic::rewrite::{Admission, Plan, RESULT_STEPS, Refusal, Region, admit, matched};
use crate::logic::{Data, Equation, Literal, Program, Term, Ty, reads, term};

use after::After;
pub use replace::{Instance, Kept, Offer};
use strict::Forms;

mod after;
pub mod certified;
pub mod chain;
mod replace;
pub mod run;
mod steps;
mod strict;
#[cfg(test)]
#[path = "region_tests.rs"]
mod tests;

/// A program in one revision, with the addresses of its code.
#[derive(Clone, Copy)]
pub struct Source<'a> {
    pub modules: &'a [Module],
    pub provenance: &'a BTreeMap<String, ModuleIdentity>,
    /// Closed from the same modules.
    pub closed: &'a ClosedCode,
    /// What `interfaces_hash` gives for the modules: the constructors of a type
    /// are in no body.
    pub interfaces: FactHash,
    pub lang: &'a LangTypes,
}

/// A region of one revision. Only [`Source::take`] makes one.
#[derive(Debug, Clone)]
pub struct Taken<'a> {
    module: &'a str,
    function: &'a str,
    place: RewritePlace,
    term: RewriteTerm,
    interfaces: FactHash,
    region: Region<'a>,
    data: Data,
    scope: Scope,
}

/// Why a place gives no region.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NotTaken {
    /// There is no such function, or its body has no such place.
    Nowhere,
    /// The way goes into a form whose names and runs are not read yet, such as
    /// a loop or a handler.
    Under,
    /// The type of the region is not known, or is outside the domain.
    Type(String),
    /// The region, its function or what they reach has no address: a function
    /// of the host has none.
    NoAddress,
}

/// Why a replacement is not put into a program.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Stale {
    /// The place, the region, what the function reaches or what the program
    /// declares is not what it was.
    Region,
    /// The expression is not the one with this address.
    Candidate,
    /// What the module says about who owns a value would not hold any more: a
    /// caller may write to a pair that was new and is now an argument.
    Ownership,
    /// The new part reaches the function that it stands in, and may never end.
    Recursive,
    /// The new part names a module that needs its own, so neither of them can
    /// start first.
    Cycle,
    /// The new part is no expression of the compiler: this is wrong with it.
    Form(String),
}

/// What is known where a region stands.
#[derive(Debug, Clone, Default)]
struct Scope {
    type_params: Vec<String>,
    dicts: Vec<String>,
    /// In the order bound, each name once.
    locals: Vec<(String, Option<TypeRef>)>,
    facts: Vec<(Rc<str>, Fact)>,
    /// How many branches the way went into.
    branches: usize,
}

/// That two terms of a type are equal.
type Fact = (Option<TypeRef>, Term, Term);

impl<'a> Source<'a> {
    /// The part of `function` in `module` at `path`, whose steps count the parts
    /// of an expression in the order of [`Expr::each_child`].
    ///
    /// # Errors
    ///
    /// Where there is none, or its place is not understood.
    pub fn take(
        &self,
        module: &'a str,
        function: &'a str,
        path: &[u32],
    ) -> Result<Taken<'a>, NotTaken> {
        let item = (self.modules.iter())
            .find(|ir| ir.name == module)
            .and_then(|ir| ProofLookup::Value.find(ir, module, function))
            .ok_or(NotTaken::Nowhere)?;
        let ItemKind::Value {
            type_params,
            dicts,
            body,
            ..
        } = &item.kind
        else {
            return Err(NotTaken::Nowhere);
        };
        let mut scope = Scope {
            type_params: type_params.clone(),
            dicts: dicts.clone(),
            ..Scope::default()
        };
        let body = path
            .iter()
            .try_fold(body, |at, &step| scope.enter(at, step))?;

        let mut data = Data::new();
        let mut read = |ty: &TypeRef| declared_type(ty, &mut data, self, self.lang);
        let ty = match scope.type_of(body).as_ref().map(&mut read) {
            Some(Ty::Refused(why)) => return Err(NotTaken::Type(why)),
            Some(ty) => ty,
            None => return Err(NotTaken::Type("its type is not in the IR".into())),
        };
        let locals = (scope.locals.iter())
            .map(|(name, ty)| {
                let ty = ty.as_ref().map(&mut read);
                let unknown = || Ty::Refused("its type is not in the IR".into());
                (Rc::from(&**name), ty.unwrap_or_else(unknown))
            })
            .collect();
        let facts = (scope.facts.iter())
            .filter_map(|(name, (ty, left, right))| {
                let equation = Equation {
                    ty: read(ty.as_ref()?),
                    left: left.clone(),
                    right: right.clone(),
                };
                Some((name.clone(), equation))
            })
            .collect();
        let owner = CodeMemberId::from_provenance_value(self.provenance, module, function);
        let owner = owner.and_then(|id| self.closed.get(&id));
        Ok(Taken {
            module,
            function,
            place: RewritePlace {
                owner: owner.ok_or(NotTaken::NoAddress)?,
                path: path.to_vec(),
            },
            term: self.address(&scope, body).ok_or(NotTaken::NoAddress)?,
            interfaces: self.interfaces,
            region: Region {
                body,
                ty,
                locals,
                facts,
            },
            data,
            scope,
        })
    }

    fn address(&self, scope: &Scope, body: &Expr) -> Option<RewriteTerm> {
        let scope = RewriteScope {
            type_params: &scope.type_params,
            dicts: &scope.dicts,
            locals: &scope.locals,
        };
        RewriteTerm::new(scope, body, self.provenance, self.closed)
    }

    /// The address of `candidate` in the place of `taken`.
    pub fn candidate(&self, taken: &Taken, candidate: &Expr) -> Option<RewriteTerm> {
        self.address(&taken.scope, &taken.typed(candidate))
    }

    /// Whether the region may be replaced under `plan`.
    ///
    /// # Errors
    ///
    /// As [`admit`].
    pub fn admit(&self, taken: &Taken, plan: Plan) -> Result<Admission, Refusal> {
        admit(plan, &taken.region, &taken.data, (self, self.lang))
    }

    /// The module of `taken` with `candidate` in its place, in this revision of
    /// the program. `checked` is the address that the replacement was checked
    /// under. What this gives back is not validated.
    ///
    /// # Errors
    ///
    /// When this revision has something else there, `candidate` is another
    /// expression, or the program may not end with it.
    pub fn put(
        &self,
        taken: &Taken,
        checked: &RewriteTerm,
        candidate: &Expr,
    ) -> Result<Module, Stale> {
        let now = self.take(taken.module, taken.function, &taken.place.path);
        let same = now.is_ok_and(|now| {
            (&now.place, &now.term, now.interfaces) == (&taken.place, &taken.term, taken.interfaces)
        });
        let module = (self.modules.iter()).find(|ir| ir.name == taken.module);
        let (true, Some(module)) = (same, module) else {
            return Err(Stale::Region);
        };
        if self.candidate(taken, candidate).as_ref() != Some(checked) {
            return Err(Stale::Candidate);
        }
        let mut changed = module.clone();
        let part = part_mut(&mut changed, taken.function, &taken.place.path);
        *part.ok_or(Stale::Region)? = taken.typed(candidate);
        let (view, mut work) = (self.view(), RESULT_STEPS);
        Forms::new(*self, &view).strict(taken, &changed, &mut work)?;
        let after = After::new(self.modules, slice::from_ref(&changed));
        after.allows((taken.module, taken.function), candidate)?;
        after.starts(taken.module)?;
        if keeps_ownership(module, &changed) {
            Ok(changed)
        } else {
            Err(Stale::Ownership)
        }
    }
}

/// The part of `function` in `module` at `path`.
fn part<'m>(module: &'m Module, function: &str, path: &[u32]) -> Option<&'m Expr> {
    let body = module.items.iter().find_map(|item| match &item.kind {
        ItemKind::Value { name, body, .. } if name == function => Some(body),
        _ => None,
    });
    path.iter().try_fold(body?, |at, &step| {
        let mut children = Vec::new();
        at.each_child(&mut |child| children.push(child));
        children.get(usize::try_from(step).ok()?).copied()
    })
}

fn part_mut<'m>(module: &'m mut Module, function: &str, path: &[u32]) -> Option<&'m mut Expr> {
    let body = (module.items.iter_mut()).find_map(|item| match &mut item.kind {
        ItemKind::Value { name, body, .. } if name == function => Some(body),
        _ => None,
    });
    path.iter().try_fold(body?, |at, &step| {
        let mut children = Vec::new();
        at.each_child_mut(&mut |child| children.push(child));
        children.into_iter().nth(usize::try_from(step).ok()?)
    })
}

/// Whether what `before` says about who owns its values holds of `after` too.
fn keeps_ownership(before: &Module, after: &Module) -> bool {
    let [before, after] =
        [before, after].map(|module| ModuleOwnershipPlan::for_module(module, &|_, _| None));
    let mut summaries = before.summaries.iter();
    summaries.all(|(name, old)| (after.summaries.get(name)).is_some_and(|new| says(new, old)))
        && (before.evidence.iter()).all(|claim| after.evidence.contains(claim))
}

/// Whether a caller may still believe `old` of a function that `new` is about.
/// `ConsumedNoRetain` is no promise to it: the analysis also says that of a
/// parameter that is kept under another name.
fn says(new: &OwnershipSummary, old: &OwnershipSummary) -> bool {
    use ParamRetention::{ExclusiveWrite, ReadLoanOnly};
    (old.result == ResultOwnership::SharedOrUnknown || old.result == new.result)
        && old.required_capabilities == new.required_capabilities
        && old.params.len() == new.params.len()
        && (old.params.iter().zip(&new.params)).all(|(old, new)| {
            let promised = matches!(old.retention, ReadLoanOnly | ExclusiveWrite);
            old.non_duplicable == new.non_duplicable
                && (!promised || old.retention == new.retention)
        })
}

impl Taken<'_> {
    /// `candidate` with the type that the region has in the IR.
    fn typed(&self, candidate: &Expr) -> Expr {
        let mut candidate = candidate.clone();
        if let Some(ty) = &self.region.body.ty {
            candidate.ty = Some(ty.clone());
        }
        candidate
    }

    pub fn place(&self) -> &RewritePlace {
        &self.place
    }

    /// The address of the region.
    pub fn term(&self) -> &RewriteTerm {
        &self.term
    }

    /// What the modules of its program declared.
    pub fn interfaces(&self) -> FactHash {
        self.interfaces
    }

    pub fn region(&self) -> &Region<'_> {
        &self.region
    }

    /// The data types that the region and its locals have.
    pub fn data(&self) -> &Data {
        &self.data
    }
}

impl Program for Source<'_> {
    fn item(&self, module: &str, name: &str) -> Option<&Item> {
        let ir = self.modules.iter().find(|ir| ir.name == module)?;
        ProofLookup::Value.find(ir, module, name)
    }

    fn instance(&self, module: &str, name: &str) -> Option<(&InstanceInfo, &[(String, Expr)])> {
        let ir = self.modules.iter().find(|ir| ir.name == module)?;
        match &ProofLookup::Instance.find(ir, module, name)?.kind {
            ItemKind::Instance { info, methods } => Some((info, methods)),
            _ => None,
        }
    }

    fn data(&self, module: &str, name: &str) -> Result<&TypeDecl, String> {
        declaration(self.modules.iter().find(|ir| ir.name == module), name)
    }
}

impl Scope {
    /// Goes to the part `step` of `at`, with what is known there.
    fn enter<'e>(&mut self, at: &'e Expr, step: u32) -> Result<&'e Expr, NotTaken> {
        let step = usize::try_from(step).map_err(|_| NotTaken::Nowhere)?;
        match &at.kind {
            ExprKind::Lambda { params, body } if step == 0 => {
                for param in params {
                    self.bind(&param.pat, param.ty.as_ref(), &param.binder_types);
                }
                Ok(body)
            }
            ExprKind::Block(stmts, result) => {
                for stmt in stmts.iter().take(step) {
                    self.after(stmt);
                }
                match stmts.get(step) {
                    None if step == stmts.len() => Ok(result),
                    None => Err(NotTaken::Nowhere),
                    Some(Stmt::Fun { .. }) => Err(NotTaken::Under),
                    Some(
                        Stmt::Let { value, .. }
                        | Stmt::Var { value, .. }
                        | Stmt::Assign(_, value)
                        | Stmt::Expr(value),
                    ) => Ok(value),
                }
            }
            ExprKind::If(condition, yes, no) => match step {
                0 => Ok(condition),
                1 | 2 => {
                    self.branch(condition, Some(truth(step == 1)), &[]);
                    Ok(if step == 1 { yes } else { no })
                }
                _ => Err(NotTaken::Nowhere),
            },
            ExprKind::Match(scrutinee, arms) => {
                let Some(mut step) = step.checked_sub(1) else {
                    return Ok(scrutinee);
                };
                for arm in arms {
                    let guard = arm.guard.as_ref();
                    if step > usize::from(guard.is_some()) {
                        step -= 1 + usize::from(guard.is_some());
                        continue;
                    }
                    let bound = self.bind(&arm.pat, None, &arm.binder_types);
                    self.branch(scrutinee, matched(&arm.pat, scrutinee.span), &bound);
                    return Ok(match guard {
                        Some(guard) if step == 0 => guard,
                        Some(guard) => {
                            self.branch(guard, Some(truth(true)), &[]);
                            &arm.body
                        }
                        None => &arm.body,
                    });
                }
                Err(NotTaken::Nowhere)
            }
            ExprKind::App { .. }
            | ExprKind::Tuple(_)
            | ExprKind::List(_)
            | ExprKind::Record(_)
            | ExprKind::Field(..)
            | ExprKind::Binary(..)
            | ExprKind::Not(_)
            | ExprKind::Neg(..)
            | ExprKind::Unwrap(_)
            | ExprKind::Ignore(_)
            | ExprKind::Await(_)
            | ExprKind::Task(_) => {
                let mut children = Vec::new();
                at.each_child(&mut |child| children.push(child));
                children.get(step).copied().ok_or(NotTaken::Nowhere)
            }
            _ => Err(NotTaken::Under),
        }
    }

    /// What holds after `stmt`.
    fn after(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Let {
                pat,
                binder_types,
                value,
            } => {
                let bound = self.bind(pat, value.ty.as_ref(), binder_types);
                if let Pat::Bind(name) = pat {
                    let fact = matched(pat, value.span);
                    self.learn(format!("let {name}"), value, fact, &bound);
                }
            }
            Stmt::Fun { name, ty, .. } => self.local(name, ty.clone()),
            // a variable is no local: a read of it is outside the domain
            Stmt::Var { .. } | Stmt::Assign(..) | Stmt::Expr(_) => {}
        }
    }

    /// Binds the names of `pat`, and gives them back.
    fn bind<'p>(
        &mut self,
        pat: &'p Pat,
        ty: Option<&TypeRef>,
        types: &[(String, TypeRef)],
    ) -> Vec<&'p str> {
        let mut names = Vec::new();
        pat.binders(&mut names);
        for name in &names {
            let own = types.iter().find(|(n, _)| n == name).map(|(_, ty)| ty);
            let whole = ty.filter(|_| matches!(pat, Pat::Bind(_)));
            self.local(name, own.or(whole).cloned());
        }
        names
    }

    /// Binds `name`, which hides an earlier one and what was known of it.
    fn local(&mut self, name: &str, ty: Option<TypeRef>) {
        self.locals.retain(|(n, _)| n != name);
        (self.facts).retain(|(_, (_, left, right))| !reads(left, name) && !reads(right, name));
        self.locals.push((name.to_owned(), ty));
    }

    /// The branch where `expr` gave `value`, which reads the names `bound` there.
    fn branch(&mut self, expr: &Expr, value: Option<Term>, bound: &[&str]) {
        self.branches += 1;
        self.learn(format!("branch {}", self.branches), expr, value, bound);
    }

    /// That `expr`, which stands before the names `bound`, gave `value`. In
    /// `let x = not x` the two are not the same `x`.
    fn learn(&mut self, name: String, expr: &Expr, value: Option<Term>, bound: &[&str]) {
        let (Ok(left), Some(value)) = (term(expr), value) else {
            return;
        };
        if !bound.iter().any(|name| reads(&left, name)) {
            let fact = (self.type_of(expr), left, value);
            self.facts.push((name.into(), fact));
        }
    }

    fn type_of(&self, expr: &Expr) -> Option<TypeRef> {
        let local = || match &expr.kind {
            ExprKind::Local(name) => {
                let found = self.locals.iter().find(|(n, _)| n == name);
                found.and_then(|(_, ty)| ty.clone())
            }
            _ => None,
        };
        expr.ty.clone().or_else(local)
    }
}

fn truth(value: bool) -> Term {
    Term::Lit(Literal(Lit::Bool(value)))
}
