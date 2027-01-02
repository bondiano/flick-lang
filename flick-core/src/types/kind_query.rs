use std::mem;
use std::sync::atomic::AtomicBool;

use super::convert::TyVar;
use super::ty::{Index, Type};
use super::type_let::{BudgetKind, CostReport, EvalBudget, EvalStats, Fuel, Stop};
use super::{
    Builtins, Checker, ForeignBackendSpec, Kind, Limits, Options, StaticContext, Thresholds,
    Watched, builtin_env, builtins, checker_in, convert,
};
use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::iface::Interface;
use crate::resolve::{Module, ModuleSyntax};
use crate::source::{FileId, Span};
use crate::syntax::cst::Token;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::lexer::lex;
use crate::syntax::parse_type_at;

#[path = "kind_query_display.rs"]
mod display;
use display::{format_interactive_type, inspect_bare_name};

/// Interactive reduction outcome for a type-level query (`hover` or `:k`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypeQueryStatus {
    /// Non-reducible type, kind, or unsaturated type-level function.
    Plain,
    /// Saturated computation reduced to a value (`truncated` when display caps fired).
    Computed { value: String, truncated: bool },
    /// Reduction stalled on a neutral/rigid scrutinee.
    Blocked {
        scrutinee: String,
        partial: Option<String>,
    },
    /// Reduction stopped at a primitive domain check.
    Domain { reason: String },
    /// Reduction stopped at an interactive budget or resource limit.
    Exhausted {
        kind: BudgetKind,
        limit: u64,
        reason: String,
    },
    /// Reduction observed cancellation and must never be rendered as a computed type.
    Cancelled,
}

impl TypeQueryStatus {
    /// Appends this reduction status onto `out`. When `multiline` is true, each
    /// clause begins with `"\n  "`; otherwise `" "` precedes `=` and `"  "` precedes `--`.
    pub fn append_to(&self, out: &mut String, multiline: bool) {
        let eq_sep = if multiline { "\n  " } else { " " };
        let note_sep = if multiline { "\n  " } else { "  " };
        match self {
            Self::Plain => {}
            Self::Computed { value, .. } => {
                out.push_str(eq_sep);
                out.push_str("= ");
                out.push_str(value);
            }
            Self::Blocked { scrutinee, partial } => {
                if let Some(partial) = partial {
                    out.push_str(eq_sep);
                    out.push_str("= ");
                    out.push_str(partial);
                    out.push_str("  -- blocked on `");
                } else {
                    out.push_str(note_sep);
                    out.push_str("-- blocked on `");
                }
                out.push_str(scrutinee);
                out.push('`');
            }
            Self::Domain { reason } | Self::Exhausted { reason, .. } => {
                out.push_str(note_sep);
                out.push_str("-- ");
                out.push_str(reason);
            }
            Self::Cancelled => {
                out.push_str(note_sep);
                out.push_str("-- reduction cancelled");
            }
        }
    }
}

/// Kind and bounded reduction result of an interactive type query.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeQueryReport {
    pub kind: Kind,
    pub kind_display: String,
    pub status: TypeQueryStatus,
    pub stats: EvalStats,
    /// Where `stats` were spent, when the query asked.
    pub costs: Option<CostReport>,
}

/// Caller context and resource bounds for [`evaluate_type_query`].
pub struct TypeQueryOptions<'a> {
    /// Checked declarations of the open module (including private `type let` helpers).
    pub own_declarations: Option<&'a Interface>,
    /// Enclosing lexical rigid type variables `(name, kind)` in scope at the cursor.
    pub local_vars: &'a [(String, Kind)],
    pub budget: EvalBudget,
    pub cancelled: Option<&'a AtomicBool>,
    /// How many of the most expensive calls to report, at most
    /// [`MAX_CALLS`](super::type_let::MAX_CALLS); 0 records none.
    pub calls: usize,
}

impl Default for TypeQueryOptions<'_> {
    fn default() -> Self {
        Self {
            own_declarations: None,
            local_vars: &[],
            budget: EvalBudget::INTERACTIVE,
            cancelled: None,
            calls: 0,
        }
    }
}

/// Formats `kind`, adding an explicit `forall k ….` prefix when `Kind::Var`s appear.
#[must_use]
pub fn format_kind_scheme(kind: &Kind) -> String {
    let mut vars = Vec::new();
    collect_kind_vars(kind, &mut vars);
    if vars.is_empty() {
        kind.to_string()
    } else {
        format!("forall {}. {kind}", vars.join(" "))
    }
}

fn collect_kind_vars(kind: &Kind, out: &mut Vec<String>) {
    match kind {
        Kind::Var(name) => {
            if !out.iter().any(|existing| existing == name) {
                out.push(name.clone());
            }
        }
        Kind::Row(inner) | Kind::List(inner) => collect_kind_vars(inner, out),
        Kind::Arrow(a, b) | Kind::Fun(a, b) | Kind::App(a, b) => {
            collect_kind_vars(a, out);
            collect_kind_vars(b, out);
        }
        Kind::Tuple(items) => {
            for item in items {
                collect_kind_vars(item, out);
            }
        }
        _ => {}
    }
}

/// Parses `text` as a Flick type expression via [`crate::syntax::parse_type_at`]
/// and infers its [`Kind`] through [`KindStore`] in an environment with
/// `syntax`'s imports, `imported` module interfaces, and `builtins`.
pub fn infer_type_kind(
    text: &str,
    file: FileId,
    module_name: &str,
    syntax: &ModuleSyntax,
    imported: &dyn Fn(&str) -> Option<Interface>,
    builtins: &[Interface],
) -> Result<Kind, Vec<Diagnostic>> {
    evaluate_type_query(
        text,
        file,
        module_name,
        syntax,
        imported,
        builtins,
        &TypeQueryOptions::default(),
    )
    .map(|report| report.kind)
}

/// Evaluates an interactive type/kind query with bounded, cancellable reduction.
#[allow(clippy::too_many_lines)]
pub fn evaluate_type_query(
    text: &str,
    file: FileId,
    module_name: &str,
    syntax: &ModuleSyntax,
    imported: &dyn Fn(&str) -> Option<Interface>,
    builtins_slice: &[Interface],
    query_opts: &TypeQueryOptions<'_>,
) -> Result<TypeQueryReport, Vec<Diagnostic>> {
    let (raw, mut diagnostics) = lex(text, file);
    if diagnostics.iter().any(|d| d.severity == Severity::Error) {
        return Err(diagnostics);
    }
    let mut tokens = Vec::with_capacity(raw.len());
    for t in &raw {
        if t.kind != K::Eof {
            tokens.push(Token {
                kind: t.kind,
                start: t.start,
                end: t.end,
            });
        }
    }
    let Some(fragment) = parse_type_at(text, file, &tokens, &[]) else {
        let len = u32::try_from(text.len()).unwrap_or(0);
        return Err(vec![Diagnostic::error(
            codes::S007,
            "expected a type expression",
            Span::new(file, 0, len),
        )]);
    };
    diagnostics.extend(fragment.diagnostics);
    if let Some(trailing) = tokens
        .iter()
        .find(|t| t.start >= fragment.end && !t.kind.is_trivia())
    {
        diagnostics.push(Diagnostic::error(
            codes::S007,
            format!("unexpected `{}` after type expression", trailing.text(text)),
            Span::new(file, trailing.start, trailing.end),
        ));
    }
    if diagnostics.iter().any(|d| d.severity == Severity::Error) {
        return Err(diagnostics);
    }

    let owned;
    let builtins_env = if let Some(by_class) = builtins::are_builtins(builtins_slice) {
        builtin_env(by_class)
    } else {
        owned = Builtins::new(builtins_slice);
        &owned
    };
    let module = Module {
        name: module_name,
        file,
        text,
        generated: u32::MAX,
        tree: &fragment.tree,
        syntax,
    };
    let watched = Watched::default();
    let foreign_backend = ForeignBackendSpec::default();
    let options = Options {
        local: &|_| true,
        limits: Limits::default(),
        no_let_assert: false,
        thresholds: Thresholds::default(),
        watched: &watched,
        stages_by_class: false,
        foreign_backend: &foreign_backend,
        validate_foreign_metadata: false,
        native_overrides: None,
        plugin_attributes: &[],
    };
    let mut checker = checker_in(
        &module,
        imported,
        builtins_env,
        options,
        StaticContext::default(),
    );
    if let Some(own) = query_opts.own_declarations {
        let _ = checker.env.learn(own);
        for export in &own.exports {
            if export.entity.module == module_name {
                checker
                    .env
                    .declare(export.entity.namespace, &export.entity.name);
            }
        }
    }
    for (name, kind) in query_opts.local_vars {
        checker.cx.tyvars.push(TyVar {
            name: name.clone(),
            ty: Type::Var(name.clone()),
            kind: kind.clone(),
        });
    }

    let mut node = &fragment.tree;
    while node.kind == K::ParenType {
        let Some(inner) = node.nodes().next() else {
            break;
        };
        node = inner;
    }

    if let Some(report) = inspect_bare_name(&mut checker, node) {
        return Ok(report);
    }

    // Elaborate without eager compile-budget reduction so interactive step/depth
    // bounds and cancellation govern every reduction step.
    checker.let_args += 1;
    let (raw_ty, raw_kind) = if node.kind == K::NameType && !node.has_token(K::NoneKw) {
        checker
            .type_name(node, convert::Free::Quantify)
            .unwrap_or((Type::Error, Kind::Type))
    } else {
        let expected = checker.kinds.fresh();
        let ty = checker.ty(node, &expected, convert::Free::Quantify);
        (ty, expected)
    };
    checker.let_args -= 1;

    diagnostics.extend(mem::take(&mut checker.diagnostics));
    if diagnostics.iter().any(|d| d.severity == Severity::Error) {
        return Err(diagnostics);
    }

    let resolved_kind = resolve_query_kind(&mut checker, &raw_ty, &raw_kind);
    let kind_display = format_kind_scheme(&resolved_kind);

    let mut fuel = Fuel::interactive(query_opts.budget, query_opts.cancelled);
    if query_opts.calls > 0 {
        fuel = fuel.profiled();
    }
    if fuel.check_cancelled().is_err() {
        return Ok(TypeQueryReport {
            kind: resolved_kind,
            kind_display,
            status: TypeQueryStatus::Cancelled,
            stats: fuel.stats,
            costs: None,
        });
    }

    let expanded = expand_transparent_call_aliases(&checker, &raw_ty);
    if !has_saturated_call(&checker, &expanded) {
        return Ok(TypeQueryReport {
            kind: resolved_kind,
            kind_display,
            status: TypeQueryStatus::Plain,
            stats: fuel.stats,
            costs: None,
        });
    }

    let status = match checker.normalize_index(&expanded, &mut fuel) {
        Err(Stop::Cancelled) => TypeQueryStatus::Cancelled,
        Err(Stop::Budget(kind)) => {
            let limit = query_opts.budget.limit(kind);
            let what = match kind {
                BudgetKind::Steps => format!("{limit} steps"),
                BudgetKind::Depth => format!("depth {limit}"),
                BudgetKind::Nodes => format!("{limit} nodes"),
                BudgetKind::SymbolBytes => format!("{limit} UTF-8 symbol bytes"),
                BudgetKind::IntBits => format!("{limit}-bit integer range"),
            };
            let reason = format!("reduction stopped: exceeded interactive budget ({what})");
            TypeQueryStatus::Exhausted {
                kind,
                limit,
                reason,
            }
        }
        Err(Stop::Limit(why)) => TypeQueryStatus::Exhausted {
            kind: BudgetKind::IntBits,
            limit: i128::BITS.into(),
            reason: format!("reduction stopped: {why}"),
        },
        Err(Stop::Domain(why)) => TypeQueryStatus::Domain {
            reason: format!("reduction stopped: {why}"),
        },
        Err(Stop::Stuck) => TypeQueryStatus::Blocked {
            scrutinee: blocked_scrutinee(&checker, fuel.blocked.as_ref()),
            partial: None,
        },
        Ok(normal) => {
            let zonked = checker.zonk(&normal);
            if has_saturated_call(&checker, &zonked) {
                let scrutinee = blocked_scrutinee(&checker, fuel.blocked.as_ref());
                let raw_zonked = checker.zonk(&expanded);
                let partial = (zonked != raw_zonked)
                    .then(|| format_interactive_type(&checker, &zonked, &resolved_kind).0);
                TypeQueryStatus::Blocked { scrutinee, partial }
            } else {
                let (value, truncated) = format_interactive_type(&checker, &zonked, &resolved_kind);
                TypeQueryStatus::Computed { value, truncated }
            }
        }
    };

    let spent = match &status {
        TypeQueryStatus::Exhausted { kind, .. } => *kind,
        _ => BudgetKind::Steps,
    };
    Ok(TypeQueryReport {
        kind: resolved_kind,
        kind_display,
        status,
        stats: fuel.stats,
        costs: fuel.costs(spent, query_opts.calls),
    })
}

fn blocked_scrutinee(checker: &Checker<'_>, blocked: Option<&Type>) -> String {
    blocked.map_or_else(
        || "_".to_owned(),
        |b| format_interactive_type(checker, &checker.zonk(b), &Kind::Type).0,
    )
}

fn resolve_query_kind(checker: &mut Checker<'_>, raw_ty: &Type, raw_kind: &Kind) -> Kind {
    let is_index_fn = raw_ty.contains(&mut |t| matches!(t, Type::Index(_)));
    if !is_index_fn {
        return checker.kinds.zonk(raw_kind, true);
    }
    let partial = checker.kinds.zonk(raw_kind, false);
    let mut names = Vec::new();
    collect_kind_vars(&partial, &mut names);
    let mut metas: Vec<(super::ty::MetaOccurrence, String)> = Vec::new();
    name_open_metas(&partial, &mut names, &mut metas)
}

fn name_open_metas(
    kind: &Kind,
    used: &mut Vec<String>,
    metas: &mut Vec<(super::ty::MetaOccurrence, String)>,
) -> Kind {
    match kind {
        Kind::Meta(m) => {
            if let Some((_, existing)) = metas.iter().find(|(k, _)| k == m) {
                return Kind::Var(existing.clone());
            }
            let chosen = ["k", "l", "m", "n"]
                .into_iter()
                .find(|&c| !used.iter().any(|u| u == c))
                .map_or_else(|| format!("k{}", metas.len() + 1), str::to_owned);
            used.push(chosen.clone());
            metas.push((m.clone(), chosen.clone()));
            Kind::Var(chosen)
        }
        Kind::Row(inner) => Kind::Row(Box::new(name_open_metas(inner, used, metas))),
        Kind::List(inner) => Kind::List(Box::new(name_open_metas(inner, used, metas))),
        Kind::Arrow(a, b) => Kind::Arrow(
            Box::new(name_open_metas(a, used, metas)),
            Box::new(name_open_metas(b, used, metas)),
        ),
        Kind::Fun(a, b) => Kind::Fun(
            Box::new(name_open_metas(a, used, metas)),
            Box::new(name_open_metas(b, used, metas)),
        ),
        Kind::App(a, b) => Kind::App(
            Box::new(name_open_metas(a, used, metas)),
            Box::new(name_open_metas(b, used, metas)),
        ),
        Kind::Tuple(items) => {
            let mut out = Vec::with_capacity(items.len());
            for k in items {
                out.push(name_open_metas(k, used, metas));
            }
            Kind::Tuple(out)
        }
        other => other.clone(),
    }
}

fn expand_transparent_call_aliases(checker: &Checker<'_>, ty: &Type) -> Type {
    let unfolded = checker.unfold_aliases(ty, false);
    unfolded.map_children(&mut |child| expand_transparent_call_aliases(checker, child))
}

fn has_saturated_call(checker: &Checker<'_>, ty: &Type) -> bool {
    ty.contains(&mut |part| {
        matches!(
            part,
            Type::Index(index)
                if matches!(&**index, Index::Apply { fun, args }
                    if checker.fun_arity(fun).is_some_and(|arity| args.len() >= arity))
        )
    })
}
