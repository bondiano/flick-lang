//! The statics of λFlick (`docs/formal/core.md` §2) as type inference.
//!
//! Each rule of §2.3 is one function, named after it, in `expr.rs` and
//! `handlers.rs`; patterns and `Exh` (§2.4) are in `pattern.rs`, `Gen`
//! (§2.5) in `generalize.rs`, and dictionaries (§1.6) in `dicts.rs`. The parts a declarative rule guesses are found
//! by unification: a type is a meta until a use fixes it, a row grows
//! from the inclusions `ρ ⊆ ρ'` its uses need and is settled to the least
//! one (`rows.rs`). The checker only accepts what the rules derive; it may
//! reject what they derive by a guess it does not make (as flick-core
//! may), and a program of the corpus it rejects is a discrepancy to record.
//!
//! The judgement `Γ ⊢ e : τ ! φ` is `infer`/`check` returning `τ`, with
//! `φ` accumulated in `self.stage`. The forms of the run time (§3.6),
//! which the translation never makes, are typed in `runtime.rs`, so that
//! Preservation can be checked on the states of the machine (the model properties, `just model`).

mod bindings;
mod callback_bounds;
mod capabilities;
mod coercions;
pub mod compat;
mod constants;
mod dicts;
mod exclusive;
mod expr;
mod generalize;
mod handle;
mod handlers;
mod handlers_errors;
mod match_errors;
mod modules;
mod overlay;
mod pattern;
mod regions;
mod row_facts;
mod row_instances;
mod row_primitives;
mod rows;
mod runtime;
mod subtyping;
pub mod trace;
mod type_calls;
mod unify;
mod variant;
mod widen;
mod zonk;

#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_callback_rows;
#[cfg(test)]
mod tests_ffi;
#[cfg(test)]
mod tests_forall;
#[cfg(test)]
mod tests_leases;
#[cfg(test)]
mod tests_stores;
#[cfg(test)]
mod tests_variance;

use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt;
use std::hash::BuildHasher;
use std::mem;
use std::rc::Rc;

use flick_core::types::PURE_OVER_CAPABILITY;
use flick_ir::StorageFieldMode;

use crate::decls::Decls;
use crate::eval::Program;
use crate::syntax::{Con, Name, Path, RowPrimitive, Term};
use crate::types::{Caps, Fields, Kind, Premise, Row, Scheme, Stage, Type, Var};

pub use compat::{
    CompatibilityError, check_migration_fn, check_scheme_compatibility, check_swap_value,
    format_scheme, is_closed_source_term, is_closed_source_value,
};
pub(crate) use constants::prim_scheme;
pub(crate) use generalize::{Inst, in_regions, substitute};
pub(crate) use modules::map_type_children;
pub(crate) use regions::{live_service, scope_service};
pub use runtime::check_config;

/// A rule whose premise fails, and why.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeError {
    pub rule: &'static str,
    pub message: String,
}

impl fmt::Display for TypeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "({}) {}", self.rule, self.message)
    }
}

pub type Check<T> = Result<T, TypeError>;

pub fn error<T>(rule: &'static str, message: impl Into<String>) -> Check<T> {
    Err(TypeError {
        rule,
        message: message.into(),
    })
}

type PendingRowPrimitive = (RowPrimitive, Type, Vec<(Name, Scheme)>);

/// What a meta is solved to.
#[derive(Clone, Debug)]
enum Solved {
    Type(Type),
    Row(Row),
    Fields(Fields),
    Caps(Caps),
}

#[derive(Clone)]
struct Slot {
    level: u32,
    solved: Option<Solved>,
}

/// A premise an instance needs, with what its place assumes.
#[derive(Clone)]
struct PremiseNeed {
    premise: Premise,
    givens: Vec<Premise>,
    /// What the match arms around teach of the rigid variables.
    learned: row_facts::Givens,
}

/// A deferred compiler-owned structural dictionary check with its lexical scope.
type StructuralPending = (Name, Rc<[Term]>, Type, Vec<(Name, Scheme)>);

/// Cloned to try one more way of typing a configuration (`handlers.rs`
/// `match_`).
#[derive(Clone)]
pub struct Checker<'d> {
    decls: &'d Decls,
    /// The program's top-level terms, for the instances checked at each use.
    globals: Option<&'d HashMap<Path, Term>>,
    slots: Vec<Slot>,
    /// How many `let`s deep the right side being checked is, for `Gen`.
    level: u32,
    /// `Γ`: the locals in scope, innermost last.
    locals: Vec<(Name, Scheme)>,
    /// Known constructors, keyed by lexical index in Γ, most recent last.
    variants: Vec<(usize, Rc<Con>)>,
    /// `φ` of the expression being checked so far.
    stage: Stage,
    /// The stage a signed lambda/task permits at this checking position.
    stage_bound: Option<Stage>,
    /// `ρ ⊆ ρ'` whose left side waits for a meta to be solved.
    pending: Vec<(Row, Row, row_facts::Givens)>,
    /// `τ ≡ τ'` where a call of a `type let` waits for a meta to be solved.
    calls: Vec<(Type, Type, row_facts::Givens)>,
    /// Fresh open tails added when widening a closed row that fixed a type
    /// variable under subsumption; closed to `none` when settled.
    widened_rows: Vec<Row>,
    /// The rows that took what a runtime stage uses: `let` quantifies no
    /// unknown call row (`core.md` §2.5, item 5).
    call_rows: Vec<Row>,
    /// Open capture-row metas created for inferred lambdas/tasks; any left
    /// unsolved after holds settle close to `∅`.
    inferred_caps: Vec<u32>,
    widened_pure_stages: BTreeSet<(u32, u32)>,
    /// Calls of a value at a still-open widened pure stage `R⟨?r; ?e⟩`: the
    /// placeholder row `?l` that takes `Live C` of its qualifier `C` only if
    /// that stage ends up runtime (`widen.rs` `settle_deferred_live`).
    deferred_live: Vec<(u32, u32, u32, Caps)>,
    /// Rows before normalization merges overlapping named instances.
    row_instances: Vec<(Row, row_facts::Givens)>,
    solving_row_upper: bool,
    /// Compiler-owned instances waiting for the type of their record.
    structural: Vec<StructuralPending>,
    /// Compiler-solved row-field witnesses (`HasField` / `HasMutableField` / `HasAtomicField`).
    row_fields: Vec<(StorageFieldMode, Type)>,
    row_primitives: Vec<PendingRowPrimitive>,
    /// Erased premises that wait to be shown.
    premises: Vec<PremiseNeed>,
    /// The premises of the signatures and constructors around.
    premise_givens: Vec<Premise>,
    capability_facts: capabilities::Facts,
    /// Operands of `<`, `<=`, `>`, `>=`, checked once their type is known.
    ordered: Vec<Type>,
    /// `Owned` payloads checked at the end: those that instantiating a scheme
    /// fixed, and those of literals, whose code has its captures only then.
    owned_forms: Vec<Type>,
    /// `for` sources whose container type was still a meta at `Const::SeqIter`:
    /// `(source_type, element_meta, Iterable givens in scope)`.
    iterables: Vec<(Type, Type, Vec<Type>)>,
    /// Counter of the rigid variables a signature introduces.
    rigid: u32,
    /// Lexical level at which each opened existential module witness was introduced.
    witness_levels: HashMap<u32, u32>,
    /// `Ψ`: the type of each cell of `μ`, when a configuration is checked.
    store: Vec<Type>,
    /// Whether a configuration is checked: the rules of §3.6 apply.
    config: bool,
    /// Obligations and `scope`s of `docs/formal/regions.md` §2.
    regions: regions::Regions,
    /// What the rigid variables equal in the arms of GADT matches being
    /// checked, innermost last: the substitution θ the arm is typed under.
    equalities: Vec<(Name, Solved)>,
    row_equalities: Vec<(Row, Row)>,
    cap_equalities: Vec<(Caps, Caps)>,
    /// Whether `≡` may equate a rigid variable: the result of a constructor
    /// of a GADT against the type of the matched value.
    refining: bool,
    /// The module of the definition being checked: its opaque aliases
    /// are their representations.
    module: Name,
    /// What each subterm was typed at, when a certificate is wanted.
    trace: Option<trace::Trace>,
    /// The scheme and instance of the variable or global just typed.
    instanced: Option<(Scheme, Vec<Inst>)>,
    /// The opaque aliases subsumption is unfolding on both sides: one met
    /// again inside its own unfolding is equal by its arguments.
    unfolding: Vec<Path>,
    /// While a pattern of a `match` is checked, the rows it added an error
    /// to, each by the variable that stands for the rest of it.
    error_rows: Option<Vec<Var>>,
    /// The top-level value being checked and its scheme; once its body is
    /// skolemized, at the regions the body is checked at, through which its
    /// recursive uses go.
    pub own: Option<(Path, Scheme)>,
    /// Enclosing lexical type, row, capture and region variables in scope for
    /// local signatures, innermost last.
    tyvars: Vec<(Name, Inst)>,
    // Each lexical state region, its eager uses for the value restriction,
    // and whether a runtime step of its own, not local code, ran in it.
    local_blocks: Vec<(Type, u64, bool)>,
    /// The index in `local_blocks` of each open shared loan's region,
    /// innermost last.
    shared_loans: Vec<usize>,
    /// The index in `local_blocks` of each view frozen by an exclusive loan
    /// of one of its fields, innermost last.
    frozen_blocks: Vec<usize>,
}

/// `σ` as the model reads a signature: with the `Live` elision adds
/// (`regions/live.rs`), which `formal/Formal/Live/ElideSchemes.lean` proves
/// to be `Ty.elide` of the core for the Prelude.
pub fn elided(decls: &Decls, s: &Scheme) -> Scheme {
    Checker::new(decls).live_scheme(s)
}

impl<'d> Checker<'d> {
    pub fn new(decls: &'d Decls) -> Self {
        Checker {
            decls,
            globals: None,
            slots: Vec::new(),
            level: 0,
            locals: Vec::new(),
            variants: Vec::new(),
            stage: Stage::Pure,
            stage_bound: None,
            pending: Vec::new(),
            calls: Vec::new(),
            widened_rows: Vec::new(),
            call_rows: Vec::new(),
            inferred_caps: Vec::new(),
            widened_pure_stages: BTreeSet::new(),
            deferred_live: Vec::new(),
            row_instances: Vec::new(),
            solving_row_upper: false,
            structural: Vec::new(),
            row_fields: Vec::new(),
            row_primitives: Vec::new(),
            premises: Vec::new(),
            premise_givens: Vec::new(),
            capability_facts: capabilities::Facts::default(),
            ordered: Vec::new(),
            owned_forms: Vec::new(),
            iterables: Vec::new(),
            rigid: 0,
            witness_levels: HashMap::new(),
            store: Vec::new(),
            config: false,
            regions: regions::Regions::default(),
            equalities: Vec::new(),
            row_equalities: Vec::new(),
            cap_equalities: Vec::new(),
            refining: false,
            module: Name::from(""),
            trace: None,
            instanced: None,
            unfolding: Vec::new(),
            error_rows: None,
            own: None,
            tyvars: Vec::new(),
            local_blocks: Vec::new(),
            shared_loans: Vec::new(),
            frozen_blocks: Vec::new(),
        }
    }

    /// The checker of a definition of `module`, which sees what its opaque
    /// types are made of.
    #[must_use]
    pub fn of_module(mut self, module: &str) -> Self {
        self.module = Name::from(module);
        self
    }

    /// `· ⊢ e : σ ! P` (§2.6): a top-level definition against its scheme,
    /// as (Let-Sig) checks the right side of a `let` with a signature.
    pub fn check_top(&mut self, e: &Term, scheme: &Scheme) -> Check<()> {
        self.stage = Stage::Pure;
        let tyvars = self.tyvars.len();
        self.exclusive_written(&scheme.body)?;
        let (expected, rigid) = self.skolemize(scheme, true);
        if let Some((path, s)) = self.own.take() {
            let own = generalize::own_regions(&self.live_scheme(&s), &s.vars, &rigid);
            self.own = Some((path, own));
        }
        let checked = self.check(e, &expected);
        self.tyvars.truncate(tyvars);
        checked?;
        self.finish()?;
        let stage = match self.zonk_stage_collapsed(&self.stage.clone()) {
            Stage::Runtime(r, e) => {
                let (r, e) = (runtime::least(r), runtime::least(e));
                if r.is_none() && e.is_none() {
                    Stage::Pure
                } else {
                    Stage::Runtime(r, e)
                }
            }
            Stage::Pure => Stage::Pure,
        };
        if stage != Stage::Pure {
            return error("Module", format!("the initialization is not pure: {stage}"));
        }
        Ok(())
    }

    /// [`Self::check_top`], and what it typed each subterm at.
    pub fn check_top_traced(&mut self, e: &Term, scheme: &Scheme) -> Check<trace::Trace> {
        self.trace = Some(trace::Trace::default());
        self.check_top(e, scheme)?;
        let trace = self.trace.take().unwrap_or_default();
        Ok(self.zonk_trace(&trace))
    }

    /// `· ⊢ e : τ ! φ`, with the rows of `τ` and `φ` settled.
    pub fn infer_top(&mut self, e: &Term) -> Check<(Type, Stage)> {
        self.stage = Stage::Pure;
        let t = self.infer(e)?;
        self.finish()?;
        let stage = self.zonk_stage_collapsed(&self.stage.clone());
        Ok((self.zonk(&t), stage))
    }

    /// Settles the rows and checks what waited for a type.
    fn finish(&mut self) -> Check<()> {
        self.solve_overlays(false)?;
        self.solve_row_primitives(false)?;
        for (src, elem, givens) in mem::take(&mut self.iterables) {
            let found = self
                .iterable_element(&src, &givens, true)?
                .expect("final iterable check either resolves an element or errors");
            self.unify(&elem, &found)?;
        }
        while !self.structural.is_empty() || !self.row_fields.is_empty() {
            for (class, fields, t, locals) in mem::take(&mut self.structural) {
                let saved = mem::replace(&mut self.locals, locals);
                let result = self.structural_fields(&class, &fields, &t);
                self.locals = saved;
                result?;
            }
            for (mode, dict) in mem::take(&mut self.row_fields) {
                self.check_row_field(mode, &dict)?;
            }
            self.solve_row_primitives(false)?;
        }
        for t in mem::take(&mut self.ordered) {
            self.ordered_operand(&t)?;
        }
        self.settle_calls()?;
        self.settle()?;
        self.check_row_instances()?;
        self.close_widened_rows()?;
        self.settle_deferred_live()?;
        self.solve_overlays(true)?;
        self.solve_row_primitives(true)?;
        self.solve_regions()?;
        // after the holds: what captured code holds is known only now
        self.settle_capabilities()?;
        self.settle_owned_forms()
    }
}

/// Checks the top-level values of the modules `modules` of `program`
/// against their schemes in `decls`; values the model writes itself
/// (derived instances) are trusted like natives, and an instance with no
/// declared head is checked at each use (`coercions.rs`).
pub fn check_program<S: BuildHasher>(
    program: &Program,
    decls: &Decls,
    modules: &HashSet<Name, S>,
) -> Vec<(Path, TypeError)> {
    // a headless instance is checked at each use (`coercions.rs`)
    let mut globals: Vec<(&Path, &Term)> = program
        .globals
        .iter()
        .filter(|(p, _)| {
            modules.contains(&p.module)
                && !program.derived.contains(*p)
                && !decls.coercions.contains_key(*p)
        })
        .collect();
    globals.sort_by(|a, b| a.0.cmp(b.0));
    let mut out = Vec::new();
    for (path, term) in globals {
        let scheme = decls.value(path).or_else(|| decls.instances.get(path));
        let mut checker = Checker::new(decls);
        checker.module = path.module.clone();
        checker.globals = Some(&program.globals);
        checker.own = scheme.map(|s| (path.clone(), s.clone()));
        let result = match scheme {
            Some(s) => checker.check_top(term, s),
            None => checker.infer_top(term).map(|_| ()),
        };
        if let Err(e) = result {
            out.push((path.clone(), e));
        }
    }
    let mut foreign: Vec<&Path> = decls
        .foreign
        .iter()
        .filter(|p| modules.contains(&p.module))
        .collect();
    foreign.sort();
    for path in foreign {
        let exempt = PURE_OVER_CAPABILITY.contains(&(&*path.module, &*path.name));
        if !exempt && decls.values.get(path).is_some_and(pure_over_capability) {
            out.push((
                path.clone(),
                TypeError {
                    rule: "G4",
                    message: format!("`{}` reads a capability with no stage, so a call after its scope would read what it released (`FLICK-F009`)", path.name),
                },
            ));
        }
    }
    out
}

/// G4: a parameter reaches a region the result does not carry, and no arrow
/// from it on runs a stage that would need the region live.
pub(super) fn pure_over_capability(s: &Scheme) -> bool {
    let names = |t: &Type| {
        let mut out = BTreeSet::new();
        regions::names_into(t, &mut out);
        out
    };
    let (mut params, mut stages, mut t) = (Vec::new(), Vec::new(), &s.body);
    loop {
        // a qualifier hides the next arrow; the final result keeps its own
        let mut arrow = t;
        while let Type::Captured(x, _) | Type::Bounded(x, _) = arrow {
            arrow = x;
        }
        let Type::Fun(p, stage, r) = arrow else { break };
        params.push(names(p));
        stages.push(stage);
        t = r;
    }
    let result = names(t);
    let used: Vec<&Name> = s
        .vars
        .iter()
        .filter(|(n, k)| *k == Kind::Region && !result.contains(n))
        .map(|(n, _)| n)
        .collect();
    params
        .iter()
        .position(|p| used.iter().any(|u| p.contains(*u)))
        .is_some_and(|i| stages[i..].iter().all(|s| matches!(s, Stage::Pure)))
}
