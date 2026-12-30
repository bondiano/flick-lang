//! `sql [params] { clauses }`, `sql scope [...] { clauses }` and
//! `sql order [...] { items }`: checked queries, reusable filter/join scopes,
//! and typed dynamic `ORDER BY` fragments over aliases of tables. What only
//! the types say is the checker's: the code holds a phantom typing function,
//! never called, whose terms state the rules of SQL in Flick (`Sql.Derive.*`),
//! and the text takes the casts and kinds a value's type decides from
//! `Sql.Param`, `Sql.SqliteParam` and `Sql.Numeric`.
//!
//! A `LEFT JOIN` makes its alias nullable, so its columns read as `Option`
//! once, however many joins make them nullable.

mod check;
mod code;
mod complete;
mod conflict;
mod expr;
mod expr_call;
mod filters;
mod format;
mod fragment;
mod header;
mod hover;
mod list;
pub mod parse;
mod parse_expr;
mod select;
mod slots;
mod text;
mod write;

use flick_plugin::{Arena, Block, Compiler, Diagnostic, Place, Span};

use crate::UNSUPPORTED;
use crate::dialect::Dialect;
use crate::shown::{Shown, ShownColumn};
pub use check::check;
pub use complete::complete;
pub use format::format;
pub use header::{
    BlockHeader, FragmentKind, FragmentTables, declared_fragment_tables, declared_types,
    parse_header,
};
pub use hover::hover;
pub use text::Sql;

/// A column given twice in a statement, or a name no table of the query has.
pub const NO_COLUMN: &str = "Q001";
pub const NO_TABLE: &str = "Q002";
pub const AMBIGUOUS: &str = "Q003";
pub const TWICE: &str = "Q004";
pub const UNGROUPED: &str = "Q005";
pub const MISPLACED: &str = "Q006";
pub const MISSING: &str = "Q007";
pub const GENERATED: &str = "Q008";
pub const UNDECLARED: &str = "Q009";
pub const NON_NULL: &str = "Q015";
pub const DYNAMIC_ORDER: &str = "Q016";
pub const UNFILTERED_WRITE: &str = "Q017";
pub const CONFLICT_TARGET: &str = "Q018";

/// Whether `block` is a query, scope, or order expression block.
pub fn is_query(block: &Block) -> bool {
    block.place == Place::Expression
}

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

/// An alias of a table in the scope of a query.
#[derive(Debug, Clone)]
pub struct Alias {
    pub name: String,
    /// How diagnostics name the table.
    pub table_name: String,
    /// The table, by its index in the query's tables, and the variable of
    /// the code that holds its columns.
    pub table: usize,
    pub var: usize,
    /// Joined with `left_join`: every column may be `NULL`.
    pub nullable: bool,
    /// How SQL column references through this alias are prefixed.
    pub sql: AliasSql,
}

/// The single polymorphic target-table alias of `sql scope on row` /
/// `sql order on row`.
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

/// An enclosing query visible inside an inline `exists`. Its grouping
/// rules apply to the columns the subquery reads from it.
struct Outer {
    scope: Scope,
    bare: Vec<(String, String)>,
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
    /// A column of the target table in a table-polymorphic scope/order.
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
    /// Spliced `Sql.Template` subquery in `exists` / `is_in`.
    Template,
    /// Spliced `Sql.Scoped` in `use $(...)`.
    Scope,
    /// Spliced `Sql.Order` in `order_by $(...)`.
    Order,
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

/// Which table bindings an enclosing query provides to a spliced `Sql.Scope`
/// or `Sql.Order`.
#[derive(Debug, Clone)]
pub enum ProvidedTables {
    /// Inside a polymorphic `sql scope on row` / `sql order on row`: the `row` parameter.
    Poly,
    /// A specific table's column record `a{var}` (e.g. `use a with $(...)` or `update T`).
    Columns(usize),
    /// A single-table `from a in T`: overlay of `a{var}` columns and `{ a = <row> }`.
    SingleTable {
        var: usize,
        alias: String,
        table: usize,
    },
    /// Multi-table query: `{ a = <row>; u = <row>; … }`.
    Aliases(Vec<(String, usize, usize)>),
}

/// The term of a value in the function of the query's types.
#[derive(Debug, Clone)]
pub enum W {
    /// `Sql.Derive.value a.column` of the alias with that variable.
    Column(usize, String),
    /// `Sql.Derive.value row.column` inside a polymorphic scope/order.
    PolyColumn(String),
    /// `Sql.Derive.nullable_column row.column` enforcing `Sql.Nullable`.
    PolyNullable(String),
    /// `Sql.Derive.use_[pred_]scope dialect provided cK`.
    UseScope {
        pred_only: bool,
        provided: ProvidedTables,
        capture: usize,
    },
    /// `Sql.Derive.use_order dialect provided cK`.
    UseOrder {
        provided: ProvidedTables,
        capture: usize,
    },
    Param(usize),
    Capture(usize),
    Literal(usize),
    Boolean(bool),
    /// A function of `Sql.Derive` applied.
    Call(&'static str, Vec<W>),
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
    pub null: bool,
    /// Whether it contains an aggregate.
    pub agg: bool,
    /// Columns used outside any aggregate, as `(alias, column)`.
    pub bare: Vec<(String, String)>,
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
            null: false,
            agg: false,
            bare: Vec::new(),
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
    pub null: bool,
    pub form: Option<Form>,
    pub known: Known,
}

/// An `UPDATE` whose `SET` clauses are all conditional, returning
/// `Option (Sql.Template d p r)`.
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
}

/// What table record a `sql scope` or `sql order` parameterizes over.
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

/// Where an expression stands: aggregates belong to `select`, `having`
/// and `order_by` only.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Phase {
    Row,
    Grouped,
}

/// What a query and its subqueries share: the parameters and placeholders,
/// the tables and aliases, the terms that must be `Bool`, what is wrong.
pub struct Cx<'b> {
    pub block: &'b Block,
    pub dialect: Dialect,
    pub compiler: &'b mut dyn Compiler,
    pub binder: Option<String>,
    pub tables: Vec<Table>,
    /// The table of each alias variable.
    pub vars: Vec<usize>,
    /// Columns referenced on the polymorphic alias of `sql scope on row` / `sql order on row`.
    pub poly_columns: Vec<PolyCol>,
    outer: Vec<Outer>,
    pub params: Vec<Param>,
    pub captures: Vec<Capture>,
    /// Enclosing optional clauses, innermost last.
    guards: Vec<usize>,
    pub literals: Vec<Literal>,
    pub slots: Vec<At>,
    pub proxies: usize,
    pub checks: Vec<W>,
    pub wrong: Vec<Diagnostic>,
}

impl Cx<'_> {
    pub fn error(&mut self, code: &str, span: Span, message: impl Into<String>) {
        self.wrong
            .push(Diagnostic::error(message, span).with_code(code));
    }

    /// `what` at `span`, which the dialect does not support.
    pub fn unsupported(&mut self, span: Span, what: &str) {
        let message = format!("{what} is not supported for {}", self.dialect.title());
        self.error(UNSUPPORTED, span, message);
    }

    /// The term and the kind of `count`: a 64-bit integer in SQLite, a
    /// `BigInt` from PostgreSQL's `bigint`.
    pub fn counted(&self) -> (&'static str, Known) {
        match self.dialect {
            Dialect::Postgres => ("counted", Known::Kind("bigint".into(), "BigInt".into())),
            Dialect::Sqlite => (
                "counted_sqlite",
                Known::Kind("integer".into(), "Int64".into()),
            ),
        }
    }

    /// The columns of the table `i`.
    pub fn columns(&self, table: usize) -> &[ShownColumn] {
        &self.tables[table].shown.columns
    }

    /// Record a column accessed on the polymorphic alias `row`.
    pub fn record_poly_column(&mut self, name: &str) {
        if !self.poly_columns.iter().any(|c| c.name == name) {
            self.poly_columns.push(PolyCol {
                name: name.to_owned(),
                nullable: false,
            });
        }
    }

    /// Mark a polymorphic alias column as requiring `Sql.Nullable`.
    pub fn require_poly_nullable(&mut self, name: &str) {
        if let Some(col) = self.poly_columns.iter_mut().find(|c| c.name == name) {
            col.nullable = true;
        } else {
            self.poly_columns.push(PolyCol {
                name: name.to_owned(),
                nullable: true,
            });
        }
    }

    /// The Flick variable name holding capture `k` (or its enclosing guard).
    pub fn capture_raw(&self, k: usize) -> String {
        format!("c{}", self.captures[k].guard.unwrap_or(k))
    }

    /// Remap slots inside a `Sql` and also all sub-Sqls of `OptionalUpdate`, `ScopeDef`, or `OrderDef`.
    fn share_captures_multi(&mut self, sqls: &mut [&mut Sql]) {
        let mut combined = Sql::default();
        for s in sqls.iter() {
            combined.0.extend(s.0.iter().cloned());
        }
        let mut slots = Vec::new();
        let mut indices = Vec::new();
        for &at in &self.slots {
            let same = slots.iter().position(|&previous| match (at, previous) {
                (At::Capture(i), At::Capture(j)) => {
                    let (a, b) = (&self.captures[i], &self.captures[j]);
                    matches!(a.role, CaptureRole::Value | CaptureRole::List)
                        && a.role == b.role
                        && a.guard.is_some() == b.guard.is_some()
                        && (!a.text.starts_with("$(") || (a.guard.is_some() && a.guard == b.guard))
                        && a.text == b.text
                        && self.same_capture_encoding(a, b)
                }
                _ => false,
            });
            indices.push(same.unwrap_or_else(|| {
                slots.push(at);
                slots.len() - 1
            }));
        }
        if slots.len() < self.slots.len() {
            for sql in sqls {
                sql.remap(&indices);
            }
            self.slots = slots;
        }
    }

    fn same_capture_encoding(&self, a: &Capture, b: &Capture) -> bool {
        let (Some(a), Some(b)) = (&a.form, &b.form) else {
            return a.form == b.form;
        };
        if a.is_via() || b.is_via() {
            return self.same_column(a, b);
        }
        let kind = |form: &Form| match form {
            Form::Table { table, column, .. } => self
                .columns(*table)
                .iter()
                .find(|c| c.name == *column)
                .map(|c| c.kind.as_str()),
            Form::Poly { .. } => None,
        };
        kind(a) == kind(b)
    }
}

/// The code of the query, scope, or order `block`, or what is wrong with it.
pub fn expand(
    block: &Block,
    dialect: Dialect,
    compiler: &mut dyn Compiler,
) -> Result<Arena, Vec<Diagnostic>> {
    let header = parse_header(block).map_err(|d| vec![d])?;
    let toks = parse::tokens(block, block.body().rest());
    let mut cx = Cx {
        block,
        dialect,
        compiler,
        binder: match &header {
            BlockHeader::Query(b) => b.as_ref().map(|t| t.text.clone()),
            BlockHeader::Fragment(..) => None,
        },
        tables: Vec::new(),
        vars: Vec::new(),
        poly_columns: Vec::new(),
        outer: Vec::new(),
        params: Vec::new(),
        captures: Vec::new(),
        guards: Vec::new(),
        literals: Vec::new(),
        slots: Vec::new(),
        proxies: 0,
        checks: Vec::new(),
        wrong: Vec::new(),
    };
    match header {
        BlockHeader::Query(binder) => {
            let parsed = parse::query(binder, &toks, block.whole()).map_err(|d| vec![d])?;
            let query = select::statement(&mut cx, &parsed);
            let declared = header::declared(block);
            if let Some(declared) = &declared {
                for p in &cx.params {
                    if !declared.contains(&p.name) {
                        let message = format!("the template declares no parameter `{}`", p.name);
                        cx.wrong
                            .push(Diagnostic::error(message, p.span).with_code(UNDECLARED));
                    }
                }
            }
            match query {
                Some(mut query) if cx.wrong.is_empty() => {
                    if let Some(opt) = &mut query.optional_update {
                        let mut all_sqls: Vec<&mut Sql> = Vec::new();
                        all_sqls.push(&mut opt.prefix);
                        for s in &mut opt.sets {
                            all_sqls.push(s);
                        }
                        all_sqls.push(&mut opt.suffix);
                        cx.share_captures_multi(&mut all_sqls);
                    } else {
                        cx.share_captures(&mut query.sql);
                    }
                    Ok(code::arena(&mut cx, &query, declared.as_deref()))
                }
                _ => Err(cx.wrong),
            }
        }
        BlockHeader::Fragment(FragmentKind::Scope, tables) => {
            let parsed = parse::query(None, &toks, block.whole()).map_err(|d| vec![d])?;
            let def = fragment::scope_block(&mut cx, &tables, &parsed);
            match def {
                Some(mut def) if cx.wrong.is_empty() => {
                    let mut all_sqls: Vec<&mut Sql> = Vec::new();
                    all_sqls.push(&mut def.joins);
                    for p in &mut def.predicates {
                        all_sqls.push(p);
                    }
                    cx.share_captures_multi(&mut all_sqls);
                    Ok(code::scope_arena(&mut cx, &def))
                }
                _ => Err(cx.wrong),
            }
        }
        BlockHeader::Fragment(FragmentKind::Order, tables) => {
            let items = parse::order_items(&toks, block.whole()).map_err(|d| vec![d])?;
            let def = fragment::order_block(&mut cx, &tables, &items);
            match def {
                Some(mut def) if cx.wrong.is_empty() => {
                    let mut all_sqls: Vec<&mut Sql> = def.items.iter_mut().collect();
                    cx.share_captures_multi(&mut all_sqls);
                    Ok(code::order_arena(&mut cx, &def))
                }
                _ => Err(cx.wrong),
            }
        }
    }
}
