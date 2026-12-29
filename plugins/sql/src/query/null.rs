//! Static and type-indexed SQL nullability tracking (`NonNull`, `Nullable`,
//! or `Dynamic` depending on `Sql.Fn` / `Sql.Expr` / CTE template captures).

/// One type-indexed nullability source whose `Sql.Nullability` is settled by
/// Flick's typechecker (`Sql.NonNull` or `Sql.Nullable`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NullAtom {
    /// Result nullability `n` of `$fn(...)` capture `k`.
    Fn(usize),
    /// Nullability `n` of `$(e)` capture `k` (`Sql.Expr` or `Option` or plain).
    Expr(usize),
    /// Nullability of column `col` read from spliced template CTE capture `k`.
    CteCol(usize, String),
    /// Intersection (`coalesce`) of two dynamic nullabilities.
    Meet(Box<Null>, Box<Null>),
}

/// Whether an elaborated SQL expression may evaluate to SQL `NULL`.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
#[allow(clippy::enum_variant_names)]
pub enum Null {
    #[default]
    NonNull,
    Nullable,
    Dynamic(Vec<NullAtom>),
}

impl Null {
    pub fn from_bool(nullable: bool) -> Self {
        if nullable {
            Null::Nullable
        } else {
            Null::NonNull
        }
    }

    pub fn is_non_null(&self) -> bool {
        matches!(self, Null::NonNull)
    }

    pub fn is_nullable(&self) -> bool {
        matches!(self, Null::Nullable)
    }

    /// Disjunction (`CASE`, binary operators, `UNION`): nullable if either side can be NULL.
    pub fn join(self, other: Null) -> Null {
        match (self, other) {
            (Null::Nullable, _) | (_, Null::Nullable) => Null::Nullable,
            (Null::NonNull, x) | (x, Null::NonNull) => x,
            (Null::Dynamic(mut a), Null::Dynamic(b)) => {
                for atom in b {
                    if !a.contains(&atom) {
                        a.push(atom);
                    }
                }
                Null::Dynamic(a)
            }
        }
    }

    /// Conjunction (`coalesce`): non-null if either side is guaranteed non-null.
    pub fn meet(self, other: Null) -> Null {
        match (self, other) {
            (Null::NonNull, _) | (_, Null::NonNull) => Null::NonNull,
            (Null::Nullable, x) | (x, Null::Nullable) => x,
            (a, b) => Null::Dynamic(vec![NullAtom::Meet(Box::new(a), Box::new(b))]),
        }
    }
}
