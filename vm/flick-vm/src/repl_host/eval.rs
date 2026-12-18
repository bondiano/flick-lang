//! Phrase, declaration, `let!`, `:handle`, and `:provide` evaluation — both
//! synchronous (with external interrupt flags) and cooperative stepped — on
//! [`ReplHost`].

use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

use flick_core::ir::memory::{Name, Program};
use flick_core::repl::{PrintLimits, PrintableValue, TypePrintContext};
use flick_core::types::Type;

use crate::debug::StepMode;
use crate::session::{EvalOutcome, HandlerKind, PrintableEvalOutcome, ReplStepOutcome};

use super::ReplHost;
use super::debug::StopReport;

/// Default VM step slice between interrupt checks when driving a debugged
/// cooperative phrase synchronously in [`ReplHost::run_active_until_stop`].
pub const DEFAULT_DEBUG_SLICE: u64 = 10_000;

/// Active cooperative REPL phrase suspended inside [`ReplHost`].
#[derive(Debug, Clone)]
pub enum ActivePhrase {
    /// Expression phrase started with [`ReplHost::start_expression`].
    Expression {
        show_entry: Option<Name>,
        value_type: Option<Type>,
        type_ctx: TypePrintContext,
        limits: PrintLimits,
    },
    /// Declaration phrase started with [`ReplHost::start_declarations`].
    Declarations {
        module: String,
        remaining: Vec<Name>,
        stdout: String,
    },
    /// `let!` phrase started with [`ReplHost::start_let_bang`].
    LetBang {
        module: String,
        val_entry: Name,
        binders: Vec<Name>,
        limits: PrintLimits,
    },
}

/// Inputs for starting a cooperative declaration phrase via
/// [`ReplHost::start_declarations`].
pub struct StartDeclarations<'a> {
    pub program: &'a Program,
    pub module: String,
    pub entries: &'a [Name],
    pub root: Option<&'a Name>,
}

/// Inputs for synchronous expression evaluation via [`ReplHost::eval_expression`].
pub struct ExpressionRequest<'a> {
    pub program: &'a Program,
    pub entry: &'a Name,
    pub show_entry: Option<&'a Name>,
    pub value_type: Option<&'a Type>,
    pub type_ctx: &'a TypePrintContext,
    pub limits: &'a PrintLimits,
    pub root: Option<&'a Name>,
    pub await_task: bool,
}

/// Inputs for starting a cooperative expression phrase via
/// [`ReplHost::start_expression`].
pub struct StartExpression<'a> {
    pub program: &'a Program,
    pub entry: &'a Name,
    pub show_entry: Option<Name>,
    pub value_type: Option<Type>,
    pub type_ctx: TypePrintContext,
    pub limits: PrintLimits,
    pub root: Option<&'a Name>,
    pub await_task: bool,
}

/// Inputs for synchronous `let!` evaluation via [`ReplHost::eval_let_bang`].
pub struct LetBangRequest<'a> {
    pub program: &'a Program,
    pub module: &'a str,
    pub rhs_entry: &'a Name,
    pub val_entry: &'a Name,
    pub binders: &'a [Name],
    pub root: Option<&'a Name>,
    pub await_task: bool,
}

/// Inputs for starting a cooperative `let!` phrase via
/// [`ReplHost::start_let_bang`].
pub struct StartLetBang<'a> {
    pub program: &'a Program,
    pub module: String,
    pub rhs_entry: &'a Name,
    pub val_entry: Name,
    pub binders: Vec<Name>,
    pub root: Option<&'a Name>,
    pub await_task: bool,
    pub limits: PrintLimits,
}

/// Outcome of advancing the active cooperative REPL phrase by one fuel slice.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReplHostStep {
    /// No cooperative phrase is active; call [`ReplHost::start_expression`] or
    /// [`ReplHost::start_let_bang`] first.
    NoActivePhrase,
    /// Fuel slice completed with more VM work remaining.
    Yielded { fuel_used: u64 },
    /// Execution paused at a debugger breakpoint, step, or raised failure.
    Stopped(StopReport),
    /// Expression phrase finished with a structured [`PrintableValue`].
    Value {
        value: PrintableValue,
        stdout: String,
    },
    /// `let!` phrase finished and committed its binders with extracted values.
    LetBang {
        binders: Vec<(String, PrintableValue)>,
        stdout: String,
    },
    /// Phrase terminated with a non-value outcome (typed error, unhandled
    /// effect, interrupt, capability denial, sandbox limit, or fault).
    Outcome(EvalOutcome),
}

impl ReplHost {
    /// Evaluates a declaration phrase, eagerly initializing `entries`.
    pub fn eval_declarations(
        &mut self,
        program: &Program,
        module: &str,
        entries: &[Name],
        root: Option<&Name>,
        interrupt: Option<&Arc<AtomicBool>>,
    ) -> EvalOutcome {
        self.session
            .eval_declarations(program, module, entries, root, interrupt)
    }

    /// Synchronously evaluates an expression phrase with optional `Show`
    /// override, auto-await, and external interrupt flag.
    pub fn eval_expression(
        &mut self,
        req: &ExpressionRequest<'_>,
        interrupt: Option<Arc<AtomicBool>>,
    ) -> PrintableEvalOutcome {
        self.session.eval_phrase_printable(
            req.program,
            req.entry,
            req.show_entry,
            req.value_type,
            req.type_ctx,
            req.limits,
            req.root,
            req.await_task,
            interrupt,
        )
    }

    /// Synchronously evaluates a `let!` phrase with optional auto-await and
    /// external interrupt flag.
    pub fn eval_let_bang(
        &mut self,
        req: &LetBangRequest<'_>,
        interrupt: Option<&Arc<AtomicBool>>,
    ) -> EvalOutcome {
        self.session.eval_let_bang(
            req.program,
            req.module,
            req.rhs_entry,
            req.val_entry,
            req.binders,
            req.root,
            req.await_task,
            interrupt,
        )
    }

    /// Evaluates and installs a session-wide `:handle` closure wrapping
    /// subsequent phrases.
    pub fn install_handler(
        &mut self,
        program: &Program,
        entry: &Name,
        root: Option<&Name>,
        kind: HandlerKind,
        handled_effects: Vec<String>,
        interrupt: Option<Arc<AtomicBool>>,
    ) -> EvalOutcome {
        self.session
            .install_handler(program, entry, root, kind, handled_effects, interrupt)
    }

    /// Evaluates and installs a session-wide `:provide` layer on top of
    /// `Host.live`.
    pub fn install_layer(
        &mut self,
        program: &Program,
        entry: &Name,
        root: Option<&Name>,
        provided_services: Vec<String>,
        interrupt: Option<Arc<AtomicBool>>,
    ) -> EvalOutcome {
        self.session
            .install_layer(program, entry, root, provided_services, interrupt)
    }

    /// Starts cooperative execution of an expression phrase.
    ///
    /// When any breakpoint or break-on-failure is armed, attaches the debugger
    /// in [`StepMode::Continue`] immediately.
    pub fn start_expression(&mut self, req: StartExpression<'_>) -> Result<(), EvalOutcome> {
        self.session.start_eval_repl_phrase(
            req.program,
            req.entry,
            req.show_entry.as_ref(),
            req.root,
            req.await_task,
        )?;
        self.debugger.begin_phrase();
        if self.debugging() {
            self.session.debug_active_eval(StepMode::Continue);
        }
        self.active = Some(ActivePhrase::Expression {
            show_entry: req.show_entry,
            value_type: req.value_type,
            type_ctx: req.type_ctx,
            limits: req.limits,
        });
        Ok(())
    }

    /// Starts cooperative execution of a declaration phrase.
    ///
    /// Returns `Ok(true)` if an active evaluation was started and must be
    /// driven via [`Self::step_phrase`], or `Ok(false)` if no value globals
    /// were present to initialize (already complete).
    pub fn start_declarations(&mut self, req: StartDeclarations<'_>) -> Result<bool, EvalOutcome> {
        let Some(remaining) = self.session.start_eval_repl_declarations(
            req.program,
            &req.module,
            req.entries,
            req.root,
        )?
        else {
            return Ok(false);
        };
        self.debugger.begin_phrase();
        if self.debugging() {
            self.session.debug_active_eval(StepMode::Continue);
        }
        self.active = Some(ActivePhrase::Declarations {
            module: req.module,
            remaining,
            stdout: String::new(),
        });
        Ok(true)
    }

    /// Starts cooperative execution of a `let!` phrase.
    pub fn start_let_bang(&mut self, req: StartLetBang<'_>) -> Result<(), EvalOutcome> {
        self.session.start_eval_repl_let_bang(
            req.program,
            &req.module,
            req.rhs_entry,
            &req.binders,
            req.root,
            req.await_task,
        )?;
        self.debugger.begin_phrase();
        if self.debugging() {
            self.session.debug_active_eval(StepMode::Continue);
        }
        self.active = Some(ActivePhrase::LetBang {
            module: req.module,
            val_entry: req.val_entry,
            binders: req.binders,
            limits: req.limits,
        });
        Ok(())
    }

    /// Advances the active cooperative phrase by up to `fuel` VM steps.
    pub fn step_phrase(&mut self, fuel: u64) -> ReplHostStep {
        let Some(active) = self.active.take() else {
            return ReplHostStep::NoActivePhrase;
        };
        match active {
            ActivePhrase::Expression {
                show_entry,
                value_type,
                type_ctx,
                limits,
            } => self.step_expression(fuel, show_entry, value_type, type_ctx, limits),
            ActivePhrase::Declarations {
                module,
                remaining,
                stdout,
            } => self.step_declarations(fuel, module, remaining, stdout),
            ActivePhrase::LetBang {
                module,
                val_entry,
                binders,
                limits,
            } => self.step_let_bang(fuel, module, val_entry, binders, limits),
        }
    }

    /// Drives the active cooperative phrase in slices of `slice_fuel` steps
    /// until it completes, hits a debugger stop, or observes `interrupt`.
    ///
    /// If `interrupt` becomes `true`, unwinds open scopes via [`Self::abandon`]
    /// and returns [`ReplHostStep::Outcome`] with the interrupted outcome.
    pub fn run_active_until_stop(
        &mut self,
        slice_fuel: u64,
        interrupt: &AtomicBool,
    ) -> ReplHostStep {
        let slice = slice_fuel.max(1);
        loop {
            if interrupt.load(Ordering::Acquire) {
                return ReplHostStep::Outcome(self.abandon());
            }
            match self.step_phrase(slice) {
                ReplHostStep::Yielded { .. } => {}
                other => return other,
            }
        }
    }

    /// Abandons the active cooperative phrase, running LIFO scope finalizers
    /// cleanly and stripping stdout already emitted at earlier debugger stops.
    pub fn abandon(&mut self) -> EvalOutcome {
        let prior_stdout = match self.active.take() {
            Some(ActivePhrase::Declarations { stdout, .. }) => stdout,
            _ => String::new(),
        };
        let mut outcome = self.session.abandon();
        if !prior_stdout.is_empty() {
            prepend_stdout(&mut outcome, &prior_stdout);
        }
        self.debugger.finish_outcome(&mut outcome);
        outcome
    }

    /// Returns `true` if a cooperative phrase evaluation is currently suspended.
    #[must_use]
    pub const fn has_active_eval(&self) -> bool {
        self.session.has_active_eval()
    }

    /// Returns buffered stdout for the active cooperative evaluation, if any.
    #[must_use]
    pub fn active_stdout(&self) -> Option<&str> {
        self.session.active_stdout()
    }

    /// Returns buffered stderr for the active cooperative evaluation, if any.
    #[must_use]
    pub fn active_stderr(&self) -> Option<&str> {
        self.session.active_stderr()
    }

    fn check_active_stop(&mut self, fuel_used: u64, prior_stdout: &str) -> ReplHostStep {
        let stop = self.session.active_stop().cloned();
        let snapshot = stop
            .as_ref()
            .and_then(|_| self.session.active_debug_snapshot(0));
        match (stop, snapshot) {
            (Some(stop), Some(snapshot)) => {
                let current = self.session.active_stdout().unwrap_or_default();
                let stdout = if prior_stdout.is_empty() {
                    current.to_owned()
                } else {
                    format!("{prior_stdout}{current}")
                };
                ReplHostStep::Stopped(self.debugger.record_stop(&stop, &snapshot, &stdout))
            }
            _ => ReplHostStep::Yielded { fuel_used },
        }
    }

    fn step_expression(
        &mut self,
        fuel: u64,
        show_entry: Option<Name>,
        value_type: Option<Type>,
        type_ctx: TypePrintContext,
        limits: PrintLimits,
    ) -> ReplHostStep {
        match self.session.step_repl_phrase_typed(
            fuel,
            show_entry.as_ref(),
            value_type.as_ref(),
            &type_ctx,
            &limits,
        ) {
            ReplStepOutcome::Yielded { fuel_used } => {
                self.active = Some(ActivePhrase::Expression {
                    show_entry,
                    value_type,
                    type_ctx,
                    limits,
                });
                self.check_active_stop(fuel_used, "")
            }
            ReplStepOutcome::Value { value, mut stdout } => {
                self.debugger.finish_stdout(&mut stdout);
                ReplHostStep::Value { value, stdout }
            }
            ReplStepOutcome::LetBang { .. } => {
                self.debugger.clear_phrase();
                ReplHostStep::Outcome(EvalOutcome::Fault {
                    message: "unexpected let_bang outcome for expression phrase".to_owned(),
                    stdout: String::new(),
                })
            }
            ReplStepOutcome::Other(mut outcome) => {
                self.debugger.finish_outcome(&mut outcome);
                ReplHostStep::Outcome(outcome)
            }
        }
    }

    fn step_declarations(
        &mut self,
        fuel: u64,
        module: String,
        mut remaining: Vec<Name>,
        mut stdout: String,
    ) -> ReplHostStep {
        let debug_mode = self.debugging().then_some(StepMode::Continue);
        match self.session.step_repl_declarations(
            fuel,
            &module,
            &mut remaining,
            &mut stdout,
            debug_mode,
        ) {
            ReplStepOutcome::Yielded { fuel_used } => {
                let step = self.check_active_stop(fuel_used, &stdout);
                self.active = Some(ActivePhrase::Declarations {
                    module,
                    remaining,
                    stdout,
                });
                step
            }
            ReplStepOutcome::Other(mut outcome) => {
                self.debugger.finish_outcome(&mut outcome);
                ReplHostStep::Outcome(outcome)
            }
            ReplStepOutcome::Value { .. } | ReplStepOutcome::LetBang { .. } => {
                self.debugger.clear_phrase();
                ReplHostStep::Outcome(EvalOutcome::Fault {
                    message: "unexpected value outcome for declaration phrase".to_owned(),
                    stdout: String::new(),
                })
            }
        }
    }

    fn step_let_bang(
        &mut self,
        fuel: u64,
        module: String,
        val_entry: Name,
        binders: Vec<Name>,
        limits: PrintLimits,
    ) -> ReplHostStep {
        match self
            .session
            .step_repl_let_bang(fuel, &module, &val_entry, &binders, &limits)
        {
            ReplStepOutcome::Yielded { fuel_used } => {
                self.active = Some(ActivePhrase::LetBang {
                    module,
                    val_entry,
                    binders,
                    limits,
                });
                self.check_active_stop(fuel_used, "")
            }
            ReplStepOutcome::LetBang {
                binders: extracted,
                mut stdout,
            } => {
                self.debugger.finish_stdout(&mut stdout);
                ReplHostStep::LetBang {
                    binders: extracted,
                    stdout,
                }
            }
            ReplStepOutcome::Value { .. } => {
                self.debugger.clear_phrase();
                ReplHostStep::Outcome(EvalOutcome::Fault {
                    message: "unexpected value outcome for let_bang phrase".to_owned(),
                    stdout: String::new(),
                })
            }
            ReplStepOutcome::Other(mut outcome) => {
                self.debugger.finish_outcome(&mut outcome);
                ReplHostStep::Outcome(outcome)
            }
        }
    }
}

fn prepend_stdout(outcome: &mut EvalOutcome, prefix: &str) {
    match outcome {
        EvalOutcome::Value { stdout, .. }
        | EvalOutcome::Declaration { stdout }
        | EvalOutcome::TypedError { stdout, .. }
        | EvalOutcome::UnhandledEffect { stdout, .. }
        | EvalOutcome::Interrupted { stdout }
        | EvalOutcome::CapabilityDenied { stdout, .. }
        | EvalOutcome::LimitExceeded { stdout, .. }
        | EvalOutcome::Fault { stdout, .. } => stdout.insert_str(0, prefix),
    }
}
