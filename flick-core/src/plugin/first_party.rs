//! The plugins linked into the compiler: those of the packages that come
//! with it, which every build has, the browser's among them.

#[cfg(feature = "commands")]
mod schema;

use std::sync::Arc;

#[cfg(feature = "commands")]
use flick_plugin::command;
use flick_plugin::{
    Arena, Block, CallSite, Compiler, Completion, DeriveTarget, Diagnostic, Fact, Highlight, Hover,
    Piece, Plugin, PluginMetadata, Published,
};
use flick_plugin_cli::Cli;
use flick_plugin_derive::{codec, server_fn};
use flick_plugin_refined::block as refined;
use flick_plugin_sql::{Dialect, Sql};
use flick_plugin_test::{Test, owns as test_head};
use flick_plugin_ui::{block as ui_block, calls, component};

use super::{Expander, Native};
use crate::implicit_packages::is_implicit_package;
use crate::syntax::{HeadCatalog, std_head_catalog, std_metadata, std_parts};
use crate::types;

/// The logical owner of the plugin linked into the compiler. Its source
/// modules may live in different implicit packages.
pub const PACKAGE: &str = "std";

/// Aggregated metadata of all first-party `std` plugins.
#[must_use]
pub fn metadata() -> &'static PluginMetadata {
    std_metadata()
}

/// The parser [`HeadCatalog`] for `std`'s implicit plugin heads.
#[must_use]
pub fn head_catalog() -> &'static HeadCatalog {
    std_head_catalog()
}

/// The standard-library source packages share the linked plugin's logical
/// owner. A host-supplied extra package does not acquire it, nor does an
/// official one from an untrusted source, which loads as an ordinary
/// package. Moving a module does not rename its plugin or its diagnostics.
pub fn has_plugin(package: &str) -> bool {
    is_implicit_package(package) && !types::is_untrusted_package(package)
}

/// The official package whose part of the linked plugin a head, derive or
/// watch of the module `module` is: the one that has the module built into
/// this run. None when no trusted package has it, and then the part does
/// not apply.
pub fn owner(module: &str) -> Option<&'static str> {
    types::implicit_package_of(module)
}

/// Whether the part of the linked plugin of the package that has `module`
/// applies to a module that sees the official packages `seen`, all of them
/// with `None`: the package is built in and seen. Otherwise the package that
/// is not seen, if one is, a package the run does not build in among them.
pub fn applies(seen: Option<&[&str]>, module: &str) -> Result<(), Option<&'static str>> {
    let owner = owner(module).ok_or_else(|| types::absent_package_of(module))?;
    if seen.is_none_or(|seen| seen.contains(&owner)) {
        Ok(())
    } else {
        Err(Some(owner))
    }
}

/// The names the linked plugin watches in modules that see the official
/// packages `seen`, all of them with `None`: those of the parts whose
/// packages apply.
pub fn watched(seen: Option<&[&str]>) -> types::Watched {
    let parts = std_parts()
        .iter()
        .filter(|part| (part.heads.first()).is_none_or(|head| applies(seen, &head.module).is_ok()));
    types::Watched::new(parts.flat_map(|part| part.watch.iter().map(String::as_str)))
}

/// The projection schemas the linked plugin declares for modules that see the
/// official packages `seen`, all of them with `None`: those of the parts whose
/// packages apply.
pub fn projections(seen: Option<&[&str]>) -> Vec<String> {
    std_parts()
        .iter()
        .filter(|part| (part.heads.first()).is_none_or(|head| applies(seen, &head.module).is_ok()))
        .flat_map(|part| part.projections.iter().cloned())
        .collect()
}

/// The logical plugin owner of a physical source package.
pub fn plugin_owner(package: &str) -> &str {
    if has_plugin(package) {
        PACKAGE
    } else {
        package
    }
}

/// The plugin linked into the compiler for `package`, its `sql` blocks for
/// PostgreSQL.
pub fn plugin(package: &str) -> Option<Arc<dyn Expander>> {
    plugin_for(package, "")
}

/// The plugin linked into the compiler for `package`, its `sql` blocks for
/// the dialect `[sql] dialect` names. Its id tells the dialects apart, so
/// no cache holds the code of one for the other.
pub fn plugin_for(package: &str, sql_dialect: &str) -> Option<Arc<dyn Expander>> {
    has_plugin(package).then(|| {
        let dialect = Dialect::named(sql_dialect);
        let id = match dialect {
            Dialect::Postgres => PACKAGE.to_owned(),
            Dialect::Sqlite => format!("{PACKAGE}+sqlite"),
        };
        let std = Std {
            sql: Sql { dialect },
        };
        Arc::new(Native::new(id, std)) as Arc<dyn Expander>
    })
}

/// `std`'s first-party plugin as a contributor of CLI commands (`schema export`).
#[cfg(feature = "commands")]
pub fn std_commands() -> &'static (dyn Plugin + Send + Sync) {
    static STD: Std = Std {
        sql: Sql {
            dialect: Dialect::Postgres,
        },
    };
    &STD
}

/// The plugin of std: `cli` blocks and `deriving Cli.Value`, `server fn`,
/// `codec`, `sql table`, `suite` and `test`, and the derives of the
/// witnesses of the Prelude.
struct Std {
    sql: Sql,
}

/// Whether `block` is a `cli` block.
fn cli(block: &Block) -> bool {
    flick_plugin_cli::metadata()
        .heads
        .iter()
        .any(|h| h.head == block.head)
}

/// The state of `sql` and that of the tests, which follows it after a zero
/// byte when there is one: JSON has none. A group without tests keeps the
/// state of `sql` alone, as its caches have it.
fn split(state: &[u8]) -> (&[u8], &[u8]) {
    match state.iter().position(|&b| b == 0) {
        Some(at) => (&state[..at], &state[at + 1..]),
        None => (state, &[]),
    }
}

impl Plugin for Std {
    fn metadata(&self) -> PluginMetadata {
        metadata().clone()
    }

    // the state is the tables' and migrations' of `sql`, and the order of the
    // tests of each module: the others keep none
    fn collect(&self, blocks: &[Block], compiler: &mut dyn Compiler) -> Vec<u8> {
        let sql: Vec<Block> = (blocks.iter())
            .filter(|b| b.head == "sql")
            .cloned()
            .collect();
        let mut state = self.sql.collect(&sql, compiler);
        let tests = Test.collect(blocks, compiler);
        if !tests.is_empty() {
            state.push(0);
            state.extend(tests);
        }
        state
    }

    fn publish(&self, state: &[u8]) -> Vec<Published> {
        self.sql.publish(split(state).0)
    }

    fn expand(
        &self,
        block: &Block,
        state: &[u8],
        compiler: &mut dyn Compiler,
    ) -> Result<Arena, Vec<Diagnostic>> {
        match block.head.as_str() {
            "server" => server_fn::expand(block, compiler),
            "codec" => codec::expand(block, compiler),
            "sql" => self.sql.expand(block, split(state).0, compiler),
            head if test_head(head) => Test.expand(block, split(state).1, compiler),
            "component" => component::expand(block, compiler),
            "ui" => ui_block::expand(block, compiler),
            "refined" => refined::expand(block, compiler),
            _ => Cli.expand(block, state, compiler),
        }
    }

    fn check(&self, block: &Block, state: &[u8], facts: &[Fact]) -> Vec<Diagnostic> {
        match block.head.as_str() {
            "codec" => codec::check(block, facts),
            "sql" => self.sql.check(block, split(state).0, facts),
            _ => Vec::new(),
        }
    }

    fn check_structure(&self, block: &Block, facts: &flick_plugin::Structure) -> Vec<Diagnostic> {
        if block.head == "component" {
            component::check(block, facts)
        } else {
            Vec::new()
        }
    }

    // each takes the names it declared in `metadata().watch`: the event
    // policies and atom/view checks, and the `parse` of a refined type
    fn check_calls(&self, calls: &[CallSite], _state: &[u8]) -> Vec<Diagnostic> {
        let mut found = calls::check(calls);
        found.extend(flick_plugin_refined::check(calls));
        found
    }

    fn complete(
        &self,
        block: &Block,
        state: &[u8],
        offset: u32,
        member: bool,
        compiler: &mut dyn Compiler,
    ) -> Vec<Completion> {
        match block.head.as_str() {
            "sql" => (self.sql).complete(block, split(state).0, offset, member, compiler),
            _ if cli(block) => Cli.complete(block, state, offset, member, compiler),
            _ => Vec::new(),
        }
    }

    fn hover(&self, block: &Block, state: &[u8], offset: u32, facts: &[Fact]) -> Option<Hover> {
        match block.head.as_str() {
            "codec" => codec::hover(block, offset, facts),
            "sql" => self.sql.hover(block, split(state).0, offset, facts),
            head if test_head(head) => Test.hover(block, split(state).1, offset, facts),
            "component" => component::hover(block, offset),
            "ui" => ui_block::hover(block, offset),
            "refined" => refined::hover(block, offset),
            "server" => None,
            _ => Cli.hover(block, state, offset, facts),
        }
    }

    fn highlight(&self, block: &Block, state: &[u8]) -> Vec<Highlight> {
        if cli(block) {
            Cli.highlight(block, state)
        } else if test_head(&block.head) {
            Test.highlight(block, split(state).1)
        } else {
            Vec::new()
        }
    }

    fn format(
        &self,
        block: &Block,
        state: &[u8],
        compiler: &mut dyn Compiler,
    ) -> Option<Vec<Piece>> {
        match block.head.as_str() {
            "codec" => codec::format(block, compiler),
            "sql" => self.sql.format(block, split(state).0, compiler),
            head if test_head(head) => Test.format(block, split(state).1, compiler),
            "component" => component::format(block, compiler),
            "ui" => ui_block::format(block, compiler),
            "refined" => refined::format(block, compiler),
            "server" => None,
            _ => Cli.format(block, state, compiler),
        }
    }

    fn derive(
        &self,
        target: &DeriveTarget,
        class: &str,
        args: Option<&Block>,
        module: &[DeriveTarget],
        state: &[u8],
        compiler: &mut dyn Compiler,
    ) -> Result<Arena, Vec<Diagnostic>> {
        if flick_plugin_derive::owns_derive(class) {
            return flick_plugin_derive::derive(target, class, args, module);
        }
        Cli.derive(target, class, args, module, state, compiler)
    }

    #[cfg(feature = "commands")]
    fn commands(&self) -> Vec<command::Descriptor> {
        schema::descriptors()
    }

    #[cfg(feature = "commands")]
    fn run(
        &self,
        invocation: &command::Invocation,
    ) -> Result<command::Plan, Vec<command::Diagnostic>> {
        schema::run(invocation)
    }

    #[cfg(feature = "commands")]
    fn resume(
        &self,
        state: Vec<u8>,
        outputs: Vec<command::File>,
        _answers: Vec<command::Answer>,
    ) -> Result<command::Plan, Vec<command::Diagnostic>> {
        schema::resume(&state, &outputs)
    }
}
