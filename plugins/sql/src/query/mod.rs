//! `sql [params] { clauses }`, `sql scope [...] { clauses }`,
//! `sql order [...] { items }`, and `sql expr [...] { expr }`: checked
//! queries, reusable filter/join scopes, dynamic `ORDER BY`, and typed SQL
//! expressions over table aliases. What only the types say is the checker's:
//! the code holds a phantom typing function, never called, whose terms state
//! the rules of SQL in Flick (`Sql.Derive.*` / `Sql.Derive.Ext.*`), and the
//! text takes the casts and kinds a value's type decides from `Sql.Param`,
//! `Sql.SqliteParam` and `Sql.Numeric`.

mod check;
mod code;
mod complete;
mod conflict;
mod cte;
mod expr;
mod expr_call;
mod expr_ext;
mod filters;
mod format;
mod fragment;
mod header;
mod hover;
mod list;
mod null;
pub mod parse;
mod parse_expr;
mod parse_window;
mod projection;
mod select;
mod slots;
mod text;
mod types;
mod window;
mod write;

use flick_plugin::{Arena, Block, Compiler, Diagnostic, Place, Span};

use crate::UNSUPPORTED;
use crate::dialect::Dialect;
use crate::shown::ShownColumn;
pub use check::check;
pub use complete::complete;
pub use format::format;
pub use header::{
    BlockHeader, FragmentKind, FragmentTables, declared_fragment_tables, declared_types,
    parse_header,
};
pub use hover::hover;
pub use text::Sql;
pub use types::*;

/// Diagnostic codes owned by `flick-plugin-sql`.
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

/// Whether `block` is a query, scope, order, or expr expression block.
pub fn is_query(block: &Block) -> bool {
    block.place == Place::Expression
}

/// An enclosing query visible inside an inline `exists` or scalar subquery.
struct Outer {
    scope: Scope,
    bare: Vec<(String, String)>,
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
    /// CTEs currently in scope (`with` / `with recursive`).
    pub ctes: Vec<cte::CteEntry>,
    /// Columns referenced on the polymorphic alias of `sql scope/order/expr on row`.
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
    #[cold]
    #[inline(never)]
    fn error_str(&mut self, code: &str, span: Span, message: &str) {
        self.wrong
            .push(Diagnostic::error(message, span).with_code(code));
    }

    pub fn error(&mut self, code: &str, span: Span, message: impl AsRef<str>) {
        self.error_str(code, span, message.as_ref());
    }

    /// `what` at `span`, which the dialect does not support.
    #[cold]
    #[inline(never)]
    pub fn unsupported(&mut self, span: Span, what: &str) {
        let message = format!("{what} is not supported for {}", self.dialect.title());
        self.error_str(UNSUPPORTED, span, &message);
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

    /// Remap slots across multiple `Sql`s of `OptionalUpdate`, `ScopeDef`, or `OrderDef`.
    fn share_captures_multi(&mut self, sqls: &mut [&mut Sql]) {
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

/// The code of the query, scope, order, or expr `block`, or what is wrong with it.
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
        ctes: Vec::new(),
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
        BlockHeader::Fragment(FragmentKind::Expr, tables) => {
            let expr = parse::expr_body(&toks, block.whole()).map_err(|d| vec![d])?;
            let def = fragment::expr_block(&mut cx, &tables, &expr);
            match def {
                Some(mut def) if cx.wrong.is_empty() => {
                    cx.share_captures(&mut def.sql);
                    Ok(code::expr_arena(&mut cx, &def))
                }
                _ => Err(cx.wrong),
            }
        }
    }
}
