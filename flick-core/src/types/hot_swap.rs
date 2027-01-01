//! Hot-swap scheme compatibility and pure migration type checking.
//!
//! Enforces the exact scheme subsumption rule (`σ_new ≤ σ_old`) specified in
//! `docs/formal/hot-swap.md` and proved in `formal/Formal/HotSwap.lean`:
//! - generalizing a scheme is accepted; narrowing is rejected;
//! - contravariant parameter types (including capture/region qualifiers) may
//!   widen, never narrow;
//! - covariant results, effect/service/error rows, and callable capture/region
//!   qualifiers may narrow (or become pure), never widen;
//! - pure `Old -> New` migration functions must have no effect row (`effects: None`).

use std::collections::{HashMap, HashSet};
use std::error::Error;
use std::fmt;
use std::sync::LazyLock;

use crate::diagnostics::{Diagnostic, Severity};
use crate::iface::Interface;
use crate::source::{FileId, Span};
use crate::syntax::structure::Thresholds;
use crate::types::builtins::{self, builtin_env};
use crate::types::env::{Builtins, Env};
use crate::types::kinds::{Kind, KindStore};
use crate::types::unify::Store;
use crate::types::{
    Checker, ForeignBackendSpec, ItemCx, Limits, Options, ParamName, Type, Watched, classes, gadt,
    module_contract, proofs, show_type, toplevel,
    typing::{Typing, passes_dictionary},
};

static EMPTY_WATCHED: LazyLock<Watched> = LazyLock::new(Watched::default);
static EMPTY_FOREIGN_BACKEND: LazyLock<ForeignBackendSpec> =
    LazyLock::new(ForeignBackendSpec::default);
fn all_local(_: &str) -> bool {
    true
}

/// Error returned when a replacement scheme fails hot-swap compatibility
/// (`σ_new ≤ σ_old`) or a migration function fails pure `Old -> New` typing.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SchemeCompatibilityError {
    /// Human-readable reason explaining the violated typing, row, or region rule.
    pub reason: String,
    /// Rendered previous (or expected) scheme.
    pub old_scheme: String,
    /// Rendered proposed replacement (or migration) scheme.
    pub new_scheme: String,
}

impl fmt::Display for SchemeCompatibilityError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "incompatible hot-swap scheme (`{}` does not subsume `{}`): {}",
            self.new_scheme, self.old_scheme, self.reason
        )
    }
}

impl Error for SchemeCompatibilityError {}

/// Checks whether `new_scheme` subsumes `old_scheme` (`σ_new ≤ σ_old`) under
/// the loaded `interfaces` and `builtins`.
///
/// # Errors
/// Returns [`SchemeCompatibilityError`] if `new_scheme` narrows a polymorphic
/// binder, widens an effect/service/error row, narrows a contravariant
/// parameter capture/region qualifier, widens a covariant callable capture
/// qualifier, or introduces an unsatisfied class/outlives constraint.
pub fn check_scheme_subsumes(
    new_scheme: &Type,
    old_scheme: &Type,
    interfaces: &[Interface],
    builtins: &[Interface],
) -> Result<(), SchemeCompatibilityError> {
    compare(new_scheme, old_scheme, interfaces, builtins, false)
}

/// Checks whether code compiled for `old_scheme` can call a definition of
/// `new_scheme`: [`check_scheme_subsumes`], and the same class evidence in the
/// same order, which a compiled call passes as arguments.
///
/// # Errors
/// Returns [`SchemeCompatibilityError`] as [`check_scheme_subsumes`] does, and
/// when the definition takes other evidence than its callers pass.
pub fn check_replacement(
    new_scheme: &Type,
    old_scheme: &Type,
    interfaces: &[Interface],
    builtins: &[Interface],
) -> Result<(), SchemeCompatibilityError> {
    compare(new_scheme, old_scheme, interfaces, builtins, true)
}

fn compare(
    new_scheme: &Type,
    old_scheme: &Type,
    interfaces: &[Interface],
    builtins: &[Interface],
    compiled: bool,
) -> Result<(), SchemeCompatibilityError> {
    let refused = |reason| SchemeCompatibilityError {
        reason,
        old_scheme: show_type(old_scheme),
        new_scheme: show_type(new_scheme),
    };
    let owned;
    let built = if let Some(by_class) = builtins::are_builtins(builtins) {
        builtin_env(by_class)
    } else {
        owned = Builtins::new(builtins);
        &owned
    };
    let mut checker = standalone_checker(interfaces, built);
    let span = Span::new(FileId::new(0), 0, 0);

    checker.store.level += 1;
    let (old_body, _skolems, old_givens) = checker.skolemize(old_scheme);
    let passed: Vec<Type> = (old_givens.iter().filter(|given| passes_dictionary(given)))
        .cloned()
        .collect();
    checker.classes.givens.extend(old_givens);
    let (new_body, args) = checker.instantiate_args(new_scheme, span);

    if let Err(mismatch) = checker.subsume(&new_body, &old_body, span) {
        let reason = format!(
            "type mismatch between `{}` and `{}` ({mismatch:?})",
            checker.show(&new_body),
            checker.show(&old_body)
        );
        return Err(refused(reason));
    }

    checker.solve_classes(true);
    checker.solve_rows();
    checker.settle_widened();
    checker.compare_deferred();
    checker.store.level -= 1;

    if let Some(diag) = first_error(&checker.diagnostics) {
        return Err(refused(diag.message.clone()));
    }

    let settled = |evidence: Vec<Type>| -> Vec<Type> {
        (evidence.iter())
            .map(|class| checker.store.zonk(class))
            .collect()
    };
    let (passed, taken) = (settled(passed), settled(evidence(new_scheme, args)));
    if compiled && passed != taken {
        let shown = |evidence: &[Type]| match evidence {
            [] => "no evidence".to_owned(),
            classes => {
                let classes = classes.iter().map(|class| checker.show(class));
                format!("`{}`", classes.collect::<Vec<_>>().join("`, `"))
            }
        };
        return Err(refused(format!(
            "code compiled before passes {}, and the new definition takes {}",
            shown(&passed),
            shown(&taken)
        )));
    }

    Ok(())
}

/// The classes that a definition of `scheme` takes as arguments when its
/// binders are `args`.
fn evidence(scheme: &Type, args: Vec<(Kind, Type)>) -> Vec<Type> {
    let mut args = args.into_iter().map(|(_, arg)| arg);
    let mut subst = Vec::new();
    let mut taken = Vec::new();
    let mut rest = scheme;
    loop {
        rest = match rest {
            Type::Captured { ty, .. } | Type::Bounded { ty, .. } => ty,
            Type::Forall {
                vars,
                constraints,
                body,
            } => {
                subst.extend(vars.iter().map(|var| var.name.clone()).zip(&mut args));
                let classes = constraints.iter().filter(|class| passes_dictionary(class));
                taken.extend(classes.map(|class| class.substitute(&subst)));
                body
            }
            _ => return taken,
        };
    }
}

/// Checks that `migrate_scheme` is a pure function subsuming `old_ty -> new_ty`
/// (with `effects: None`, i.e. no runtime services or errors).
///
/// # Errors
/// Returns [`SchemeCompatibilityError`] if `migrate_scheme` is effectful or
/// does not accept `old_ty` and return `new_ty`.
pub fn check_migration_scheme(
    migrate_scheme: &Type,
    old_ty: &Type,
    new_ty: &Type,
    interfaces: &[Interface],
    builtins: &[Interface],
) -> Result<(), SchemeCompatibilityError> {
    let expected = Type::Fun {
        param_name: ParamName::none(),
        param: Box::new(old_ty.clone()),
        effects: None,
        stage: super::ty::ArrowStage::Pure,
        result: Box::new(new_ty.clone()),
    };
    check_replacement(migrate_scheme, &expected, interfaces, builtins)
}

/// Checks whether two closed types are mutually compatible (both `a ≤ b` and
/// `b ≤ a`) under `interfaces` and `builtins`.
#[must_use]
pub fn types_mutually_compatible(
    left: &Type,
    right: &Type,
    interfaces: &[Interface],
    builtins: &[Interface],
) -> bool {
    check_scheme_subsumes(left, right, interfaces, builtins).is_ok()
        && check_scheme_subsumes(right, left, interfaces, builtins).is_ok()
}

fn first_error(diagnostics: &[Diagnostic]) -> Option<&Diagnostic> {
    diagnostics.iter().find(|d| d.severity == Severity::Error)
}

pub(in crate::types) fn standalone_checker<'a>(
    interfaces: &[Interface],
    builtins: &'a Builtins,
) -> Checker<'a> {
    let env = Env::from_interfaces(interfaces, builtins);
    let store = Store::default();
    let kinds = KindStore::for_witnesses(store.witness_authority());
    let mut checker = Checker {
        file: FileId::new(0),
        text: "",
        generated: 0,
        expansion: None,
        derived: Vec::new(),
        env,
        static_witnesses: &[],
        #[cfg(not(slim))]
        module_file: None,
        store,
        kinds,
        diagnostics: Vec::new(),
        cx: ItemCx::default(),
        signs: HashMap::new(),
        class_signs: HashMap::new(),
        opened: Vec::new(),
        contract_types: Vec::new(),
        opened_modules: Vec::new(),
        witness_counter: 0,
        indices: super::type_let::State::default(),
        annotation_contexts: Vec::new(),
        named_witnesses: module_contract::NamedWitnesses::default(),
        sites: vec![super::effects::Site::ModuleInit],
        literals: Vec::new(),
        signatures: Vec::new(),
        equalities: Vec::new(),
        recs: Vec::new(),
        row_steps: super::passes::RowSteps::default(),
        top: toplevel::TopLevel::default(),
        options: Options {
            local: &all_local,
            limits: Limits::default(),
            no_let_assert: false,
            thresholds: Thresholds::default(),
            watched: &EMPTY_WATCHED,
            stages_by_class: true,
            foreign_backend: &EMPTY_FOREIGN_BACKEND,
            validate_foreign_metadata: false,
            native_overrides: None,
            plugin_attributes: &[],
        },
        classes: classes::State::default(),
        typing: Typing::default(),
        predicates: HashMap::new(),
        proofs: proofs::Proofs::default(),
        cells: HashMap::new(),
        labels: Vec::new(),
        owners: Vec::new(),
        sync_services: Vec::new(),
        root: None,
        calls: Vec::new(),
        field_path: Vec::new(),
        func_refs: Vec::new(),
        given_param: None,
        piped_late: None,
        holes: Vec::new(),
        hole_ok: false,
        kind_vars: Vec::new(),
        let_args: 0,
        control_effects: HashSet::new(),
        builtin: false,
        sugar: Vec::new(),
        gadt: gadt::branch::State::default(),
        error_rows: None,
        unfolding: Vec::new(),
        capability_arg_kinds: Vec::new(),
        send_capture_vars: Vec::new(),
        skip_ir_types: true,
        logic_types: false,
        mode: super::BuiltinCheckMode::Full,
    };
    checker.declare_sync_services(&[]);
    checker
}

#[cfg(test)]
mod tests;
