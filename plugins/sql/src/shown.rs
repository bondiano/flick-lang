//! What the plugin publishes of each table, for the queries of every module
//! and group: its name in the database, and each column's runtime kind, the
//! Flick type of its SQL type, the type it holds, whether it may be `NULL`,
//! what an `INSERT` must give it, and whether it holds another type than
//! its SQL type's, as a codec or an enum makes it.

use flick_plugin::{Block, Place};

use crate::dialect::Dialect;
use crate::migration::is_migration;
use crate::table;
use crate::wire::{Reader, Writer};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Shown {
    pub sql: String,
    pub columns: Vec<ShownColumn>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ShownColumn {
    pub name: String,
    pub kind: String,
    pub base: String,
    pub ty: String,
    pub nullable: bool,
    pub write: String,
    pub via: bool,
}

impl Shown {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::default();
        self.encode(&mut w);
        w.into_bytes()
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        Self::decode(&mut Reader::new(bytes))
    }

    pub fn encode(&self, w: &mut Writer) {
        w.str(&self.sql);
        w.slice(&self.columns, |w, c| {
            w.str(&c.name);
            w.str(&c.kind);
            w.str(&c.base);
            w.str(&c.ty);
            w.bool(c.nullable);
            w.str(&c.write);
            w.bool(c.via);
        });
    }

    pub fn decode(r: &mut Reader<'_>) -> Option<Self> {
        let sql = r.string()?;
        let columns = r.vec(|r| {
            Some(ShownColumn {
                name: r.string()?,
                kind: r.string()?,
                base: r.string()?,
                ty: r.string()?,
                nullable: r.bool()?,
                write: r.string()?,
                via: r.bool()?,
            })
        })?;
        Some(Self { sql, columns })
    }
}

/// A table of a module, by the name of its row type.
pub type Named = (String, String, Shown);

/// The tables the `sql table` blocks of `blocks` declare.
pub fn tables(blocks: &[Block], dialect: Dialect) -> Vec<Named> {
    let declared = (blocks.iter()).filter(|b| b.place == Place::Declaration);
    let mut out = Vec::new();
    for block in declared.filter(|b| !is_migration(b)) {
        let (Some(table), _) = table::read(block, dialect, None) else {
            continue;
        };
        let columns = (table.columns.iter())
            .map(|c| {
                let ty = block.text_of(c.ty).to_owned();
                let base = ty == c.sql.flick || ty == c.sql.exact;
                ShownColumn {
                    name: c.name.clone(),
                    kind: c.sql.kind.to_owned(),
                    base: c.sql.flick.to_owned(),
                    ty,
                    nullable: c.nullable,
                    write: c.write.to_owned(),
                    via: c.via.is_some() || !base,
                }
            })
            .collect();
        let shown = Shown {
            sql: table.sql,
            columns,
        };
        out.push((block.module.clone(), table.name, shown));
    }
    out
}
