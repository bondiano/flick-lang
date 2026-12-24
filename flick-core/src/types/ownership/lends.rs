//! Loans to foreign calls: an argument `retention call` lends, and no `owned`
//! gives away, is the caller's again when the call returns. The contract is
//! not part of the type. It stays beside the signature, in the module's
//! interface, and only a call of the function by its name reads it: as a
//! value the function drops such an argument.

use std::mem;

use flick_ir::Retention;

use super::{DiscardReason, Lender, MoveState, OwnershipCheck};
use crate::diagnostics::codes;
use crate::source::Span;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::Checker;
use crate::types::classes::Outcome;
use crate::types::ffi::{contract_word, contract_words};
use crate::types::lang::{self, Lang};
use crate::types::sugar_lints::unparen;
use crate::types::ty::{Stage, Type};
use crate::types::typing::{ForeignInfo, Ref};

/// A foreign function that borrows arguments: its name, the number of
/// arguments its host takes, and the positions it borrows.
pub type Lends = (String, usize, Vec<usize>);

/// The arguments one call lends to its foreign function.
#[derive(Debug, Clone)]
pub(in crate::types) struct ForeignLoan {
    params: Vec<usize>,
    /// The argument the host runs after.
    last: usize,
    held: Vec<usize>,
}

impl ForeignLoan {
    /// Whether the host runs after more than `args` arguments.
    pub(in crate::types) fn waits(&self, args: usize) -> bool {
        self.last >= args
    }
}

impl Checker<'_> {
    /// The arguments the foreign function `name` borrows from its caller.
    pub(in crate::types) fn foreign_lends(
        &mut self,
        name: &str,
        decl: &Node,
        group: Option<&Node>,
        scheme: &Type,
    ) {
        if lang::module_of(Lang::Dup).is_none()
            || contract_word(decl, group, "retention", self.text) != Some("call")
        {
            return;
        }
        let owned: Vec<usize> = (group.into_iter().chain([decl]))
            .flat_map(|owner| contract_words(owner, "owned", self.text))
            .filter_map(|i| i.parse().ok())
            .collect();
        let params = self.lent_params(scheme, &owned);
        if params.is_empty() {
            return;
        }
        let written = contract_word(decl, group, "arity", self.text);
        let arity = written.and_then(|n| n.parse().ok()).unwrap_or_else(|| {
            let stages = self.arrow_stages(scheme);
            let runtime = stages.iter().position(|&s| s != Stage::Pure);
            runtime.map_or(stages.len(), |i| i + 1)
        });
        self.top.lends.push((name.to_owned(), arity, params));
    }

    /// The parameters of `scheme` that cannot be duplicated and are not
    /// `owned`. Calling a `Once` consumes it, however short the host keeps it.
    fn lent_params(&mut self, scheme: &Type, owned: &[usize]) -> Vec<usize> {
        let (binders, body) = match scheme {
            Type::Forall { vars, body, .. } => (vars.as_slice(), &**body),
            other => (&[][..], other),
        };
        let givens = self.foreign_ownership_givens(scheme, binders);
        let params = self.params_of(body);
        (params.iter().enumerate())
            .filter(|(i, param)| {
                !owned.contains(i)
                    && self.once_parts(param).is_none()
                    && matches!(
                        self.check_ownership(param, &givens, Lang::Dup, &mut Vec::new(), 0),
                        Outcome::Missing(..)
                    )
            })
            .map(|(i, _)| i)
            .collect()
    }

    /// The caller of a function with a Flick body gives its arguments away,
    /// so the host that replaces the body cannot borrow a linear one.
    pub(in crate::types) fn check_native_lends(
        &mut self,
        scheme: &Type,
        params: &[Type],
        info: &ForeignInfo,
        span: Span,
    ) {
        if info.adapter.retention != Some(Retention::Call) || lang::module_of(Lang::Dup).is_none() {
            return;
        }
        let binders = match scheme {
            Type::Forall { vars, .. } => vars.as_slice(),
            _ => &[],
        };
        let givens = self.foreign_ownership_givens(scheme, binders);
        for i in self.lent_params(scheme, &info.adapter.owned) {
            if let Outcome::Missing(..) =
                self.check_ownership(&params[i], &givens, Lang::Discard, &mut Vec::new(), 0)
            {
                let shown = self.show(&params[i]);
                self.error(
                    codes::F002,
                    span,
                    format!(
                        "a native override cannot borrow the linear parameter {i} of type `{shown}` with `retention call`: the caller gives it to the function, so the host has to consume it (`owned {i}`)"
                    ),
                );
            }
        }
    }

    fn lends_of(&self, name: &Node) -> Option<&Lends> {
        let Ref::Value { module, name } = self.typing.names.get(&name.range())? else {
            return None;
        };
        let lends = if *module == self.env.module {
            &self.top.lends
        } else {
            &self.env.interface(module)?.lends
        };
        lends.iter().find(|(n, ..)| n == name)
    }

    /// Notes that `head` is applied to `args` arguments where it is written,
    /// one more when the application is the stage of a pipe.
    pub(in crate::types) fn note_callee(&mut self, head: &Node, args: &[&Node]) {
        let head = unparen(head);
        let end = args.last().map_or(head.range().1, |last| last.range().1);
        let piped = self
            .cx
            .ownership
            .piped
            .take_if(|p| *p == (head.range().0, end));
        if head.kind == K::NameExpr {
            let args = args.len() + usize::from(piped.is_some());
            self.cx.ownership.callee = Some((head.range(), args));
        }
    }

    /// Notes that `stage` is applied to the value of a pipe.
    pub(in crate::types) fn note_piped(&mut self, stage: &Node) {
        let stage = unparen(stage);
        match stage.kind {
            K::NameExpr => self.cx.ownership.callee = Some((stage.range(), 1)),
            K::AppExpr => self.cx.ownership.piped = Some(stage.range()),
            _ => {}
        }
    }

    /// What the use of `name` at type `ty` lends. Used as a value, or given
    /// fewer arguments than its host takes, a foreign function drops what it
    /// borrows, which a linear value does not allow.
    pub(in crate::types) fn lend_or_drop(&mut self, name: &Node, ty: &Type) {
        let callee = (self.cx.ownership.callee).filter(|(range, _)| *range == name.range());
        let Some((_, arity, params)) = self.lends_of(name).cloned() else {
            return;
        };
        let last = params.iter().fold(arity, |n, &i| n.max(i + 1)) - 1;
        if callee.is_some_and(|(_, args)| args > last) {
            self.cx.ownership.lent = Some(ForeignLoan {
                params,
                last,
                held: Vec::new(),
            });
            return;
        }
        let types = self.params_of(&self.whnf_captured(ty).0);
        for i in params {
            if let Some(param) = types.get(i) {
                self.ownership_discard_type(param, self.span(name), DiscardReason::Lent);
            }
        }
    }

    /// The argument `arg` of type `ty`, the `i`-th of the call `loan` is of,
    /// is checked: a local lent to the call is frozen until the host has run,
    /// and any other value lent to it is dropped.
    pub(in crate::types) fn lend_argument(
        &mut self,
        loan: &mut ForeignLoan,
        i: usize,
        arg: &Node,
        ty: &Type,
    ) {
        if loan.params.contains(&i) {
            let span = self.span(unparen(arg));
            if let Some(local) = self.direct_local_target(arg) {
                self.ownership_sync();
                let state = &mut self.cx.ownership.states[local];
                // not live before this use: that is reported
                if *state == MoveState::Moved(span) {
                    *state = MoveState::Borrowed {
                        span,
                        exclusive: false,
                        lender: Lender::ForeignCall,
                    };
                    loan.held.push(local);
                }
            } else {
                self.ownership_discard_type(ty, span, DiscardReason::Lent);
            }
        }
        if i == loan.last {
            self.end_foreign_loan(loan);
        }
    }

    /// The argument a pipe gives, the last of the call `loan` is of.
    pub(in crate::types) fn lend_piped(
        &mut self,
        loan: Option<ForeignLoan>,
        arg: &Node,
        ty: &Type,
    ) {
        if let Some(mut loan) = loan {
            let last = loan.last;
            self.lend_argument(&mut loan, last, arg, ty);
        }
    }

    /// Checks what a closure body captured and still owns at its end: it was
    /// only lent there, and the closure keeps it from every other owner.
    pub(in crate::types) fn ownership_leave_captures(
        &mut self,
        captured: &[(usize, Span)],
        exit_span: Span,
    ) {
        if self.cx.ownership.diverged {
            return;
        }
        for &(index, _) in captured {
            if self.cx.ownership.states.get(index) != Some(&MoveState::Live) {
                continue;
            }
            let ty = self.cx.locals[index].ty.clone();
            if matches!(ty, Type::Error) || self.is_unconditionally_permitted(&ty, Lang::Discard) {
                continue;
            }
            let check = OwnershipCheck::UnconsumedLinear {
                name: Some(self.cx.locals[index].name.clone()),
                ty,
                bound_at: self.local_binding_span(index),
                exit_span,
                reason: DiscardReason::ScopeExit,
                other_branch_move: None,
                givens: self.snapshot_ownership_givens(),
            };
            self.cx.ownership.checks.push(check);
        }
    }

    fn end_foreign_loan(&mut self, loan: &mut ForeignLoan) {
        self.ownership_sync();
        for local in mem::take(&mut loan.held) {
            let MoveState::Borrowed { span, .. } =
                mem::replace(&mut self.cx.ownership.states[local], MoveState::Live)
            else {
                continue;
            };
            if let Some(frame) = self.cx.ownership.loops.last_mut() {
                frame
                    .moved_outer
                    .retain(|&(i, at)| (i, at) != (local, span));
            }
            if let Some(closure) = self.cx.ownership.closures.last_mut()
                && closure.sync_borrow
            {
                closure.captured.retain(|&(i, at)| (i, at) != (local, span));
            }
        }
    }
}
