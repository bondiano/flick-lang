//! The plugin of `std` for `sql table Name "table" { column : type as T }`
//! and `sql migration N "name" { DDL }`: a table of the database as its row
//! type and the companion `Name.table` queries read it from, written or
//! built by a module's migrations, and those migrations as `migrations`.
//! What the types cannot state is checked here: the SQL types and
//! attributes of the columns and the DDL subset (`std/Q010`), a column given
//! twice (`std/Q001`), a column of another type than its SQL type's without
//! a codec (`std/Q011`), a statement that does not apply (`std/Q013`) and
//! what the dialect of the project does not support (`std/Q014`).

mod code;
mod ddl;
mod dialect;
mod editor;
mod migration;
mod query;
mod shown;
mod table;
mod wire;

pub use dialect::Dialect;
use flick_plugin::{
    Arena, Block, Compiler, Completion, Diagnostic, Fact, HeadSpec, Hover, Piece, Plugin,
    PluginMetadata, Published,
};

/// The plugin, for the dialect of the project's database.
#[derive(Debug, Clone, Copy, Default)]
pub struct Sql {
    pub dialect: Dialect,
}

/// Static metadata declared by the first-party SQL plugin.
#[must_use]
pub fn metadata() -> PluginMetadata {
    PluginMetadata {
        heads: vec![HeadSpec {
            head: "sql".into(),
            module: "Sql".into(),
            declarations: vec!["table".into(), "migration".into()],
            ..HeadSpec::default()
        }],
        watch: Vec::new(),
        derives: Vec::new(),
        own_codes: Vec::new(),
        attributes: Vec::new(),
        projections: Vec::new(),
    }
}

/// What the plugin learns from a group: the schema its migrations build,
/// and the tables its `sql table` blocks declare.
#[derive(Default)]
struct Whole {
    migrations: migration::State,
    tables: Vec<shown::Named>,
}

impl Whole {
    fn encode(&self) -> Vec<u8> {
        let mut w = wire::Writer::default();
        self.migrations.encode(&mut w);
        w.slice(&self.tables, |w, (module, name, shown)| {
            w.str(module);
            w.str(name);
            shown.encode(w);
        });
        w.into_bytes()
    }

    fn of(state: &[u8]) -> Self {
        wire::Reader::decode(state, |r| {
            let migrations = migration::State::decode(r)?;
            let tables = r.vec(|r| Some((r.string()?, r.string()?, shown::Shown::decode(r)?)))?;
            Some(Self { migrations, tables })
        })
        .unwrap_or_default()
    }
}

/// A column whose type is not the one of its SQL type, and has no codec.
pub const MISMATCH: &str = "Q011";

/// What the dialect of the project does not support.
pub const UNSUPPORTED: &str = "Q014";

impl Plugin for Sql {
    fn metadata(&self) -> PluginMetadata {
        metadata()
    }

    fn collect(&self, blocks: &[Block], _: &mut dyn Compiler) -> Vec<u8> {
        // the DDL of migrations is PostgreSQL's
        let migrations = match self.dialect {
            Dialect::Postgres => migration::collect(blocks),
            Dialect::Sqlite => migration::State::default(),
        };
        let whole = Whole {
            migrations,
            tables: shown::tables(blocks, self.dialect),
        };
        whole.encode()
    }

    fn publish(&self, state: &[u8]) -> Vec<Published> {
        let whole = Whole::of(state);
        let migrated = migration::shown(&whole.migrations);
        (whole.tables.into_iter().chain(migrated))
            .map(|(module, name, shown)| Published {
                module,
                name,
                data: shown.to_bytes(),
            })
            .collect()
    }

    fn expand(
        &self,
        block: &Block,
        state: &[u8],
        compiler: &mut dyn Compiler,
    ) -> Result<Arena, Vec<Diagnostic>> {
        if query::is_query(block) {
            return query::expand(block, self.dialect, compiler);
        }
        if migration::is_migration(block) {
            if self.dialect != Dialect::Postgres {
                let message = format!(
                    "`sql migration` is not supported for {}: its DDL is PostgreSQL's",
                    self.dialect.title()
                );
                let at = block.arguments().first().map_or(block.whole(), |t| t.span);
                return Err(vec![Diagnostic::error(message, at).with_code(UNSUPPORTED)]);
            }
            return migration::arena(block, &Whole::of(state).migrations);
        }
        match table::read(block, self.dialect, Some(&mut *compiler)) {
            (Some(table), _) => Ok(code::arena(block, &table, compiler)),
            (None, wrong) => Err(wrong),
        }
    }

    fn check(&self, block: &Block, state: &[u8], facts: &[Fact]) -> Vec<Diagnostic> {
        if query::is_query(block) {
            return query::check(block, self.dialect, facts);
        }
        if migration::is_migration(block) {
            // in another dialect its expansion already refused it
            if self.dialect != Dialect::Postgres {
                return Vec::new();
            }
            return migration::check(block, &Whole::of(state).migrations);
        }
        let (table, mut wrong) = table::read(block, self.dialect, None);
        let Some(table) = table else {
            return wrong;
        };
        for c in &table.columns {
            let Some(fact) = facts.iter().find(|f| f.span == c.ty) else {
                continue;
            };
            let Some(exact) = &fact.ty.exact else {
                continue;
            };
            if *exact != c.sql.exact {
                let message = format!(
                    "a `{}` column holds `{}`, not `{}`: give a codec with `via`",
                    c.sql.kind, c.sql.flick, fact.ty.shown
                );
                wrong.push(Diagnostic::error(message, c.ty).with_code(MISMATCH));
            }
        }
        wrong
    }

    // a migration's statements stay as written
    fn format(&self, block: &Block, _: &[u8], compiler: &mut dyn Compiler) -> Option<Vec<Piece>> {
        if query::is_query(block) {
            return query::format(block);
        }
        (!migration::is_migration(block)).then(|| editor::format(block, self.dialect, compiler))?
    }

    fn hover(&self, block: &Block, _: &[u8], offset: u32, facts: &[Fact]) -> Option<Hover> {
        if query::is_query(block) {
            return query::hover(block, offset, facts);
        }
        (!migration::is_migration(block)).then(|| editor::hover(block, self.dialect, offset))?
    }

    fn complete(
        &self,
        block: &Block,
        _: &[u8],
        offset: u32,
        member: bool,
        compiler: &mut dyn Compiler,
    ) -> Vec<Completion> {
        if query::is_query(block) {
            return query::complete(block, offset, member, compiler);
        }
        if migration::is_migration(block) {
            return Vec::new();
        }
        editor::complete(block, self.dialect, offset, compiler)
    }
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use crate::migration::UNAPPLIED;
    use crate::query::{
        AMBIGUOUS, CONFLICT_TARGET, DYNAMIC_ORDER, GENERATED, MISPLACED, MISSING, NO_COLUMN,
        NO_TABLE, NON_NULL, TWICE, UNDECLARED, UNFILTERED_WRITE, UNGROUPED,
    };
    use crate::table::{DUPLICATE, MALFORMED};
    use crate::{MISMATCH, UNSUPPORTED};

    #[test]
    fn std_explains_every_code_of_the_plugin() {
        let explain = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../packages/std/explain");
        let queries = [
            NO_COLUMN,
            NO_TABLE,
            AMBIGUOUS,
            TWICE,
            UNGROUPED,
            MISPLACED,
            MISSING,
            GENERATED,
            UNDECLARED,
            NON_NULL,
            DYNAMIC_ORDER,
            UNFILTERED_WRITE,
            CONFLICT_TARGET,
        ];
        for code in [DUPLICATE, MALFORMED, MISMATCH, UNAPPLIED, UNSUPPORTED]
            .into_iter()
            .chain(queries)
        {
            let path = explain.join(format!("{code}.md"));
            assert!(path.exists(), "no {}", path.display());
        }
    }
}
