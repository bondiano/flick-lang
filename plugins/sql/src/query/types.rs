//! Shared data structures for SQL query, scope, order, and expression elaboration.

use flick_plugin::Span;

use super::null::Null;
use super::text::Sql;
use crate::shown::Shown;

/// A table of the query, as the user names it, and its columns.
pub struct Table {
    pub written: String,
    pub at: Span,
    pub shown: Shown,
}

/// How an alias formats its column references in emitted SQL.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum AliasSql {
    /// Normal `"alias"."column"`.
    #[default]
    Quoted,
    /// Unquoted `EXCLUDED."column"` inside `on_conflict … do_update`.
    Excluded,
    /// Bare `"column"` inside `on_conflict (…) where <index_predicate>`.
    Unqualified,
}

/// What an alias reads from: a declared `sql table` or a `with` CTE.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AliasSource {
    Table { table: usize, var: usize },
    Cte(usize),
}

/// An alias of a table or CTE in the scope of a query.
#[derive(Debug, Clone)]
pub struct Alias {
    pub name: String,
    /// How diagnostics name the table or CTE.
    pub table_name: String,
    pub source: AliasSource,
    /// Joined with `left_join`: every column may be `NULL`.
    pub nullable: bool,
    /// How SQL column references through this alias are prefixed.
    pub sql: AliasSql,
}

impl Alias {
    pub fn table_var(&self) -> Option<(usize, usize)> {
        match self.source {
            AliasSource::Table { table, var } => Some((table, var)),
            AliasSource::Cte(_) => None,
        }
    }
}

/// The single polymorphic target-table alias of `sql scope on row` /
/// `sql order on row` / `sql expr on row`.
#[derive(Debug, Clone)]
pub struct PolyAlias {
    pub name: String,
}

/// A column referenced on the polymorphic alias `row`.
#[derive(Debug, Clone)]
pub struct PolyCol {
    pub name: String,
    pub nullable: bool,
}

/// The aliases a query or scope sees.
#[derive(Debug, Clone, Default)]
pub struct Scope {
    pub aliases: Vec<Alias>,
    pub poly: Option<PolyAlias>,
}

/// How a value crosses the driver, when a column decides it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Form {
    Table {
        table: usize,
        column: String,
        /// Whether the column holds another type than its SQL type's.
        via: bool,
    },
    /// A column of the target table in a table-polymorphic scope/order/expr.
    Poly { column: String },
}

impl Form {
    pub fn is_via(&self) -> bool {
        matches!(self, Form::Table { via: true, .. })
    }

    pub fn is_poly(&self) -> bool {
        matches!(self, Form::Poly { .. })
    }
}

/// What the plugin knows of the type of a value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Known {
    /// The runtime kind of a value of a SQL type, without a codec, and the
    /// Flick type of the SQL type.
    Kind(String, String),
    /// A column with a codec, or of an enum.
    Via,
    Unknown,
}

impl Known {
    /// The runtime kind, when the plugin knows it.
    pub fn kind(&self) -> Option<&str> {
        match self {
            Known::Kind(kind, _) => Some(kind),
            _ => None,
        }
    }
}

/// A placeholder: a parameter, a capture or a literal, by index.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum At {
    Param(usize),
    Capture(usize),
    Literal(usize),
}

/// A named parameter of the query.
pub struct Param {
    pub list: bool,
    pub name: String,
    pub span: Span,
    pub slot: usize,
    pub nullable: bool,
    pub form: Option<Form>,
    pub proxy: usize,
}

/// What role a `$` capture plays in a query or fragment.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CaptureRole {
    /// Scalar placeholder value (or Option guard of `where_some` / `join_some`).
    Value,
    /// List placeholder for `in_list`.
    List,
    /// Spliced `Sql.Template` subquery in `exists` / `is_in` / `with`.
    Template,
    /// Spliced `Sql.Scoped` in `use $(...)`.
    Scope,
    /// Spliced `Sql.Order` or `Sql.Expr` in `order_by $(...)`.
    Order,
    /// Extensible `Sql.Fn` capture in `$fn(...)`.
    Fn,
    /// Disjoint `$(e)` splice (`Sql.Expr` or value) in expression position.
    SpliceExpr,
    /// Strict `Sql.Expr` splice (`group_by $(dim)`, `partition_by $(dim)`, `order_by desc $(dim)`).
    ExprOnly,
    /// `Bool` guard of `where_when`.
    BoolGuard,
    /// Three-state `Sql.Filter` of `where_filter`.
    FilterThree,
    /// Optional value of `set_some`.
    SetOpt,
    /// Three-state `Sql.Patch` of `set_patch`.
    SetPatch,
}

/// A value of the program, `$name`, `$name.field` or `$(e)`, passed beside
/// the text: its expression and where its `$` is.
pub struct Capture {
    pub role: CaptureRole,
    /// The capture controlling this clause, if this is the guard itself
    /// or a use of its value. Each use can have its own column codec.
    pub guard: Option<usize>,
    pub text: String,
    /// The whole capture, `$` with it.
    pub span: Span,
    pub inner: Span,
    pub slot: usize,
    pub form: Option<Form>,
    pub proxy: usize,
}

/// A literal passed beside the text.
pub struct Literal {
    pub at: Span,
    pub slot: usize,
    pub proxy: usize,
}

/// One alias binding supplied to a spliced `Sql.Scope`, `Sql.Order`, or `Sql.Expr`.
#[derive(Debug, Clone)]
pub enum ProvidedAlias {
    Table(String, usize, usize),
    Cte(String, usize),
}

/// Which table bindings an enclosing query provides to a spliced `Sql.Scope`,
/// `Sql.Order`, or `Sql.Expr`.
#[derive(Debug, Clone)]
pub enum ProvidedTables {
    /// Inside a polymorphic `sql scope/order/expr on row`: the `row` parameter.
    Poly,
    /// A specific table's column record `a{var}` (e.g. `use a with $(...)` or `update T`).
    Columns(usize),
    /// A single-table `from a in T`: overlay of `a{var}` columns and `{ a = <row> }`.
    SingleTable {
        var: usize,
        alias: String,
        table: usize,
    },
    /// Multi-table or CTE query: `{ a = <row>; u = <row>; … }`.
    Aliases(Vec<ProvidedAlias>),
}

/// The term of a value in the function of the query's types.
#[derive(Debug, Clone)]
pub enum W {
    /// `Sql.Derive.value a.column` of the alias with that variable.
    Column(usize, String),
    /// `Sql.Derive.value row.column` inside a polymorphic scope/order/expr.
    PolyColumn(String),
    /// `Sql.Derive.nullable_column row.column` enforcing `Sql.Nullable`.
    PolyNullable(String),
    /// `Sql.Derive.use_[pred_]scope dialect provided cK`.
    UseScope {
        pred_only: bool,
        provided: ProvidedTables,
        capture: usize,
    },
    /// `Sql.Derive.Ext.check_order_splice ...`.
    UseOrder {
        provided: ProvidedTables,
        capture: usize,
    },
    /// `Sql.Derive.Ext.fn_dialect dialect cK`.
    FnDialect(usize),
    /// `Sql.Derive.Ext.fn_call cK <args_tuple>`.
    FnCall {
        capture: usize,
        args: Vec<W>,
    },
    /// `Sql.Derive.Ext.check_splice_expr ...`.
    SpliceExpr {
        provided: ProvidedTables,
        capture: usize,
    },
    /// `Sql.Derive.Ext.use_expr_dialect` + `use_expr_tables`.
    UseExpr {
        provided: ProvidedTables,
        capture: usize,
    },
    /// `Sql.Derive.Ext.expr_base_of cK`.
    ExprBase(usize),
    /// `Sql.Derive.Ext.maybe_by <null_proxy> w`.
    MaybeBy(Null, Box<W>),
    /// `Sql.Derive.Ext.require_nullable <null_proxy>`.
    RequireNullable(Null),
    /// `Sql.Derive.Ext.subquery_dialect dialect cK`.
    CteTemplate(usize),
    /// `Sql.Derive.Ext.expr_base_of ((Sql.Derive.Ext.subquery_dialect dialect cK).col)`.
    CteColBase(usize, String),
    Param(usize),
    Capture(usize),
    Literal(usize),
    Boolean(bool),
    /// A function of `Sql.Derive` applied.
    Call(&'static str, Vec<W>),
    /// A function of `Sql.Derive.Ext` applied.
    ExtCall(&'static str, Vec<W>),
    /// `Sql.Derive.sum` or `avg` of a proxy.
    Num(&'static str, usize, Box<W>),
    /// `(w : _)`, its type a fact `check` reads at the span.
    Fact(Box<W>, Span),
    /// A term at the span of the user's expression it stands for.
    At(Box<W>, Span),
    /// The variable of a proxy.
    Proxy(usize),
    /// A variable of the code.
    Raw(String),
    Unit,
    Error,
}

/// An elaborated SQL expression.
#[derive(Debug, Clone)]
pub struct Val {
    pub sql: Sql,
    pub w: W,
    /// Whether it may be `NULL`.
    pub null: Null,
    /// Whether it contains an aggregate.
    pub agg: bool,
    /// Columns used outside any aggregate, as `(alias, column)`.
    pub bare: Vec<(String, String)>,
    /// Spliced `$(e)` captures outside aggregates, for `std/Q005` grouping checks.
    pub expr_splices: Vec<(String, usize, Span)>,
    pub form: Option<Form>,
    /// The placeholder it is.
    pub at: Option<At>,
    pub known: Known,
}

impl Val {
    pub fn plain(sql: Sql, w: W) -> Val {
        Val {
            sql,
            w,
            null: Null::NonNull,
            agg: false,
            bare: Vec::new(),
            expr_splices: Vec::new(),
            form: None,
            at: None,
            known: Known::Unknown,
        }
    }

    pub fn error() -> Val {
        Val::plain(Sql::default(), W::Error)
    }
}

/// A result of a query.
#[derive(Debug, Clone)]
pub struct Out {
    pub label: String,
    pub w: W,
    pub null: Null,
    pub form: Option<Form>,
    pub known: Known,
}

/// An `UPDATE` whose `SET` clauses are all conditional, returning
/// `Option (Sql.Template d c p r)`.
pub struct OptionalUpdate {
    pub prefix: Sql,
    pub sets: Vec<Sql>,
    pub suffix: Sql,
}

/// A checked query: its SQL, whether it mutates data, spliced scopes, and results.
pub struct Query {
    pub sql: Sql,
    pub columns: Vec<Out>,
    pub is_write: bool,
    pub used_scopes: Vec<usize>,
    pub optional_update: Option<OptionalUpdate>,
    /// True only when a 1-column `SELECT` unconditionally returns one non-null row.
    pub guaranteed_non_null_scalar: bool,
}

/// What table record a `sql scope`, `sql order`, or `sql expr` parameterizes over.
#[derive(Debug, Clone)]
pub enum FragmentTarget {
    /// Concrete aliases `(alias_name, var, table)`.
    Concrete(Vec<(String, usize, usize)>),
    /// Table-polymorphic target column record (`cx.poly_columns`).
    Poly,
}

/// A checked `sql scope` block.
pub struct ScopeDef {
    pub joins: Sql,
    pub predicates: Vec<Sql>,
    pub has_joins: bool,
    pub used_scopes: Vec<usize>,
    pub target: FragmentTarget,
}

/// A checked `sql order` block.
pub struct OrderDef {
    pub items: Vec<Sql>,
    pub target: FragmentTarget,
}

/// A checked `sql expr` block.
pub struct ExprDef {
    pub sql: Sql,
    pub w: W,
    pub null: Null,
    pub target: FragmentTarget,
}

/// Where an expression stands: aggregates belong to `Having` and `Select`;
/// window functions belong to `Select` (`select` and `order_by`) only.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Phase {
    Row,
    Having,
    Select,
}
