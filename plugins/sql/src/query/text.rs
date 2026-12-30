//! The SQL text of a query as it is built: pieces of text, the placeholder
//! of each value, dynamic fragment pieces, and the casts the type of a value
//! decides, which the code writes as `Sql.cast_open (Sql.Derive.like px) ++ …`.

/// Target table binding passed to a polymorphic `sql scope on row` /
/// `sql order on row` when spliced into a concrete query.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundTarget {
    /// Quoted SQL alias name (e.g. `"a"` or `"Accounts"`).
    pub alias: String,
    /// Table index in the enclosing query's `cx.tables`.
    pub table: usize,
}

/// A piece of the text.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Piece {
    Text(String),
    /// Placeholder for the target table's quoted alias in a polymorphic scope/order.
    TargetAlias,
    /// The placeholder of a slot, `$n`, cast as its type says.
    Slot(usize),
    /// A clause included only when the `Option` guard capture is `Some`.
    When(usize, Sql),
    /// A clause included only when the `Bool` guard capture is `true`.
    WhenBool(usize, Sql),
    /// Three-state `Sql.Filter` on a nullable column.
    FilterThree {
        capture: usize,
        column: Sql,
        slot: usize,
    },
    /// Conditional `set_some` assignment (`Option` capture).
    SetOpt {
        capture: usize,
        column: String,
        slot: usize,
    },
    /// Three-state `set_patch` assignment (`Sql.Patch` capture).
    SetPatch {
        capture: usize,
        column: String,
        slot: usize,
    },
    /// Joins contributed by a spliced `Sql.Scoped` capture.
    ScopeJoins {
        capture: usize,
        bound: Option<BoundTarget>,
    },
    /// Predicates contributed by a spliced `Sql.Scoped` capture.
    ScopePreds {
        capture: usize,
        bound: Option<BoundTarget>,
    },
    /// Ordering items contributed by a spliced `Sql.Order` or `Sql.Expr` capture.
    OrderItems {
        capture: usize,
        bound: Option<BoundTarget>,
    },
    /// Call to an extensible `Sql.Fn` (`$fn(a, b)` or binary infix).
    FnCall {
        capture: usize,
        args: Vec<Sql>,
    },
    /// Disjoint `$(e)` splice in expression position (`Sql.Expr` or value slot).
    SpliceExpr {
        capture: usize,
        slot: usize,
        bound: Option<BoundTarget>,
    },
    /// Strict `Sql.Expr`-only splice (`group_by $(dim)`, `partition_by $(dim)`, `order_by desc $(dim)`).
    ExprOnly {
        capture: usize,
        bound: Option<BoundTarget>,
    },
    /// Dynamic window `OVER (PARTITION BY … ORDER BY … <frame>)`.
    WindowSpec {
        partition: Sql,
        order: Vec<Sql>,
        frame: String,
    },
    /// Only non-empty conditions contribute a WHERE or AND.
    Where(Vec<Sql>),
    /// Dynamic-only write filters: emit `WHERE FALSE` when every predicate is
    /// empty at runtime so zero rows are affected.
    WhereSafe(Vec<Sql>),
    /// Only non-empty order items contribute an ORDER BY and commas.
    OrderBy(Vec<Sql>),
    /// Only non-empty SET assignments joined by commas.
    Sets(Vec<Sql>),
    /// `Sql.sum_cast` or `Sql.avg_cast` of a proxy.
    Cast(&'static str, usize),
    /// `Sql.Derive.Ext.<method>` of a proxy (e.g. `pg_type_cast` on CTE/CASE placeholders).
    ExtCast(&'static str, usize),
}

/// A SQL text.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Sql(pub Vec<Piece>);

impl Sql {
    pub fn text(s: impl Into<String>) -> Sql {
        Sql(vec![Piece::Text(s.into())])
    }

    pub fn slot(slot: usize) -> Sql {
        Sql(vec![Piece::Slot(slot)])
    }

    pub fn push(&mut self, s: &str) {
        if let Some(Piece::Text(last)) = self.0.last_mut() {
            last.push_str(s);
        } else {
            self.0.push(Piece::Text(s.to_owned()));
        }
    }

    pub fn append(&mut self, other: Sql) {
        for piece in other.0 {
            match piece {
                Piece::Text(s) => self.push(&s),
                other => self.0.push(other),
            }
        }
    }

    /// `prefix`, `inner` and `suffix`.
    pub fn wrap(prefix: &str, inner: Sql, suffix: &str) -> Sql {
        let mut out = Sql::text(prefix);
        out.append(inner);
        out.push(suffix);
        out
    }

    /// The texts joined by `sep`.
    pub fn join(items: impl IntoIterator<Item = Sql>, sep: &str) -> Sql {
        let mut out = Sql::default();
        for (i, item) in items.into_iter().enumerate() {
            if i > 0 {
                out.push(sep);
            }
            out.append(item);
        }
        out
    }

    /// Whether rendering this SQL requires runtime `Sql.Derive.assemble`.
    pub fn is_dynamic(&self) -> bool {
        self.0.iter().any(|p| {
            !matches!(
                p,
                Piece::Text(_) | Piece::Slot(_) | Piece::Cast(..) | Piece::ExtCast(..)
            )
        })
    }

    /// Replace slot numbers after captures with the same encoder are shared.
    pub fn remap(&mut self, indices: &[usize]) {
        for piece in &mut self.0 {
            match piece {
                Piece::Slot(n) => *n = indices[*n],
                Piece::When(_, body) | Piece::WhenBool(_, body) => body.remap(indices),
                Piece::FilterThree { column, slot, .. } => {
                    column.remap(indices);
                    *slot = indices[*slot];
                }
                Piece::SetOpt { slot, .. }
                | Piece::SetPatch { slot, .. }
                | Piece::SpliceExpr { slot, .. } => {
                    *slot = indices[*slot];
                }
                Piece::FnCall { args, .. } => {
                    for arg in args {
                        arg.remap(indices);
                    }
                }
                Piece::WindowSpec {
                    partition, order, ..
                } => {
                    partition.remap(indices);
                    for item in order {
                        item.remap(indices);
                    }
                }
                Piece::Where(items)
                | Piece::WhereSafe(items)
                | Piece::OrderBy(items)
                | Piece::Sets(items) => {
                    for item in items {
                        item.remap(indices);
                    }
                }
                Piece::Text(_)
                | Piece::TargetAlias
                | Piece::ScopeJoins { .. }
                | Piece::ScopePreds { .. }
                | Piece::OrderItems { .. }
                | Piece::ExprOnly { .. }
                | Piece::Cast(..)
                | Piece::ExtCast(..) => {}
            }
        }
    }
}

/// `"name"` with inner quotes doubled.
pub fn quote(name: &str) -> String {
    format!("\"{}\"", name.replace('"', "\"\""))
}
