//! Plugins built as WebAssembly components, run by wasmtime. Every call
//! runs in a fresh instance with a budget of fuel and memory: calls stay
//! pure, so their results can be cached, and a plugin can neither hang the
//! compiler nor take its memory. Imports other than the compiler's trap.
//! A component is compiled on its first call: a build whose blocks all come
//! from the cache never compiles it. A process keeps the plugins it loaded
//! last, by the bytes of their components, so a language server compiles
//! one once and not for every analysis; and wasmtime keeps the compiled
//! code in the user's cache directory, so the next process reads it.

use std::fs;
use std::io;
use std::mem;
use std::path::Path;
use std::str;
use std::sync::{Arc, Mutex, OnceLock, PoisonError};

use flick_core::plugin::source::BlockSource;
use flick_core::plugin::{Expander, Failure};
use flick_plugin::Compiler;
use flick_wasmtime_host::sha256_hex;
use wasmtime::Store;
use wasmtime::component::{Component, HasSelf, Linker};

use flick_backend::host::bindings::flick::command::types as command_types;
use flick_backend::host::runtime::on_call_stack;

use crate::component::{MemoryLimits, engine, memory_limits, prepare, why};

mod commands;
pub use commands::contributor;

wasmtime::component::bindgen!({
    world: "plugin",
    path: "../flick-plugin/wit",
    with: { "flick:command/types@0.1.0": flick_backend::host::bindings::flick::command::types },
});

flick_plugin::wit_conversions!(flick::plugin::types);
flick_plugin::reach_conversions!(flick::plugin::types);

/// What one call may compute and the memory it may take.
const FUEL: u64 = 1_000_000_000;
const MEMORY: usize = 64 << 20;

/// How many plugins a process keeps with what they compiled: the ones of
/// the projects open in a language server, not every one it ever loaded.
const KEPT: usize = 8;

/// The plugin of `package` in the component at `path`: the one loaded
/// before, with what it compiled, when the bytes of the file are the same.
/// The file is read and hashed each time, as a rebuilt component may keep
/// its size and its time; compiling it is what a load costs.
pub fn load(package: &str, path: &Path) -> Result<Arc<dyn Expander>, String> {
    // the latest first
    static LOADED: Mutex<Vec<Arc<Wasm>>> = Mutex::new(Vec::new());
    let read = read(package, path)?;
    let mut loaded = LOADED.lock().unwrap_or_else(PoisonError::into_inner);
    let plugin = match loaded.iter().position(|kept| kept.id == read.id) {
        Some(at) => loaded.remove(at),
        None => Arc::new(read),
    };
    loaded.insert(0, plugin.clone());
    loaded.truncate(KEPT);
    Ok(plugin)
}

fn read(package: &str, path: &Path) -> Result<Wasm, String> {
    let bytes = fs::read(path).map_err(|e| {
        let hint = match e.kind() {
            io::ErrorKind::NotFound => "; build it, as `flick run plugin` in its package does",
            _ => "",
        };
        format!("cannot read `{}`: {e}{hint}", path.display())
    })?;
    match interface_version(&bytes) {
        Some(version) if version == flick_plugin::VERSION => {}
        Some(version) => {
            return Err(format!(
                "`{}` was built for `flick:plugin@{version}`, and this flick speaks `{}`: \
                 rebuild it, as `flick run plugin` in its package does",
                path.display(),
                flick_plugin::VERSION
            ));
        }
        None => super::validate_artifact(&bytes).map_err(|e| {
            format!(
                "`{}` is no component of `flick:plugin`: {e}",
                path.display()
            )
        })?,
    }
    let id = format!("{package} {}", sha256_hex(&bytes));
    Ok(Wasm {
        id,
        bytes,
        compiled: OnceLock::new(),
        metadata: OnceLock::new(),
    })
}

/// The version of `flick:plugin` a component imports the compiler of, as
/// its import `flick:plugin/compiler@0.7.0` names it, read without compiling
/// it: a build from caches calls no plugin.
fn interface_version(bytes: &[u8]) -> Option<&str> {
    const NAME: &[u8] = b"flick:plugin/compiler@";
    let at = bytes.windows(NAME.len()).position(|w| w == NAME)? + NAME.len();
    let len = (bytes[at..].iter())
        .take_while(|b| b.is_ascii_digit() || **b == b'.')
        .count();
    str::from_utf8(&bytes[at..at + len])
        .ok()
        .filter(|v| !v.is_empty())
}

struct Wasm {
    id: String,
    bytes: Vec<u8>,
    compiled: OnceLock<Result<(Component, Linker<State>), String>>,
    metadata: OnceLock<Result<flick_plugin::PluginMetadata, String>>,
}

/// What a call of a plugin reaches: the block whose holes it asks for.
struct State {
    source: BlockSource,
    limits: MemoryLimits,
}

impl flick::plugin::types::Host for State {}

impl flick::plugin::written::Host for State {}

impl command_types::Host for State {}

impl flick::plugin::compiler::Host for State {
    fn parse_expr(
        &mut self,
        start: u32,
        end: u32,
    ) -> Result<flick::plugin::types::Hole, flick::plugin::types::Diagnostic> {
        (self.source.parse_expr(start, end))
            .map(convert::to_hole)
            .map_err(convert::to_diagnostic)
    }

    fn parse_type(
        &mut self,
        start: u32,
        end: u32,
    ) -> Result<flick::plugin::types::Hole, flick::plugin::types::Diagnostic> {
        (self.source.parse_type(start, end))
            .map(convert::to_hole)
            .map_err(convert::to_diagnostic)
    }

    fn parse_pat(
        &mut self,
        start: u32,
        end: u32,
    ) -> Result<flick::plugin::types::Hole, flick::plugin::types::Diagnostic> {
        (self.source.parse_pat(start, end))
            .map(convert::to_hole)
            .map_err(convert::to_diagnostic)
    }

    fn parse_decl(
        &mut self,
        start: u32,
        end: u32,
    ) -> Result<flick::plugin::types::Hole, flick::plugin::types::Diagnostic> {
        (self.source.parse_decl(start, end))
            .map(convert::to_hole)
            .map_err(convert::to_diagnostic)
    }

    fn parse_body(
        &mut self,
        start: u32,
        end: u32,
    ) -> Result<flick::plugin::types::Hole, flick::plugin::types::Diagnostic> {
        (self.source.parse_body(start, end))
            .map(convert::to_hole)
            .map_err(convert::to_diagnostic)
    }

    fn parse_lines(
        &mut self,
        start: u32,
        end: u32,
    ) -> Result<flick::plugin::types::Hole, flick::plugin::types::Diagnostic> {
        (self.source.parse_lines(start, end))
            .map(convert::to_hole)
            .map_err(convert::to_diagnostic)
    }

    fn read_file(&mut self, path: String) -> Result<Vec<u8>, flick::plugin::types::ReachError> {
        (self.source.read_file(&path)).map_err(reach_convert::to_error)
    }

    fn env(&mut self, name: String) -> Result<Option<String>, flick::plugin::types::ReachError> {
        (self.source.env(&name)).map_err(reach_convert::to_error)
    }

    fn literal_of(&mut self, name: String) -> Option<String> {
        self.source.literal_of(&name)
    }

    fn published(&mut self, name: String) -> Option<Vec<u8>> {
        self.source.published(&name)
    }

    fn published_names(&mut self) -> Vec<String> {
        self.source.published_names()
    }

    fn in_scope(
        &mut self,
        ns: flick::plugin::types::Namespace,
        fits: Option<String>,
    ) -> Vec<flick::plugin::types::Completion> {
        let namespace = match ns {
            flick::plugin::types::Namespace::Value => flick_plugin::Namespace::Value,
            flick::plugin::types::Namespace::Type => flick_plugin::Namespace::Type,
        };
        (self.source.in_scope(namespace, fits.as_deref()).into_iter())
            .map(convert::to_completion)
            .collect()
    }

    fn fetch(
        &mut self,
        request: flick::plugin::types::Request,
    ) -> Result<flick::plugin::types::Response, flick::plugin::types::ReachError> {
        (self.source.fetch(&reach_convert::from_request(request)))
            .map(reach_convert::to_response)
            .map_err(reach_convert::to_error)
    }
}

fn plugin_store(engine: &wasmtime::Engine, state: State) -> Store<State> {
    let mut store = Store::new(engine, state);
    store.limiter(|s| &mut s.limits);
    store
}

/// The transfer budget is separate from Wasm instruction fuel.
fn prepare_plugin(store: &mut Store<State>) -> wasmtime::Result<()> {
    let output_budget = store.hostcall_fuel();
    prepare(store, FUEL, output_budget)
}

impl Wasm {
    fn compiled(&self) -> Result<&(Component, Linker<State>), String> {
        self.compiled
            .get_or_init(|| {
                let engine = engine()?;
                let component = Component::new(engine, &self.bytes)
                    .map_err(|e| format!("is not a component: {e}"))?;
                let mut linker = Linker::new(engine);
                // every import traps, then the compiler's own replace theirs
                linker.allow_shadowing(true);
                linker
                    .define_unknown_imports_as_traps(&component)
                    .and_then(|()| {
                        Plugin::add_to_linker::<State, HasSelf<State>>(&mut linker, |s| s)
                    })
                    .map_err(|e| format!("cannot be linked: {e}"))?;
                Ok((component, linker))
            })
            .as_ref()
            .map_err(Clone::clone)
    }

    /// Runs `call` on a fresh instance with `source`, which comes back.
    fn run<R: Send>(
        &self,
        source: BlockSource,
        call: impl FnOnce(&Plugin, &mut Store<State>) -> wasmtime::Result<R> + Send,
    ) -> (Result<R, String>, BlockSource) {
        on_call_stack(|| {
            let state = State {
                source,
                limits: memory_limits(MEMORY),
            };
            let Ok(engine) = engine() else {
                return (Err("no engine".into()), state.source);
            };
            let mut store = plugin_store(engine, state);
            let result = self.compiled().and_then(|(component, linker)| {
                let plugin = prepare_plugin(&mut store)
                    .and_then(|()| Plugin::instantiate(&mut store, component, linker))
                    .map_err(|e| {
                        format!(
                            "cannot be instantiated, maybe built for another version of \
                             `flick:plugin` than {}: {e}",
                            flick_plugin::VERSION
                        )
                    })?;
                call(&plugin, &mut store).map_err(|e| why(&e))
            });
            (result, store.into_data().source)
        })
    }
}

impl Expander for Wasm {
    fn id(&self) -> &str {
        &self.id
    }

    fn metadata(&self) -> Result<flick_plugin::PluginMetadata, String> {
        self.metadata
            .get_or_init(|| {
                let (result, _) = self.run(BlockSource::default(), |plugin, store| {
                    plugin.call_metadata(store)
                });
                result.map(convert::from_metadata)
            })
            .clone()
    }

    fn collect(
        &self,
        blocks: &[flick_plugin::Block],
        source: &mut BlockSource,
    ) -> Result<Vec<u8>, String> {
        let blocks: Vec<_> = blocks.iter().map(convert::to_block).collect();
        let (result, back) = self.run(mem::take(source), |plugin, store| {
            plugin.call_collect(store, &blocks)
        });
        *source = back;
        result
    }

    fn publish(&self, state: &[u8]) -> Result<Vec<flick_plugin::Published>, String> {
        let (result, _) = self.run(BlockSource::default(), |plugin, store| {
            plugin.call_publish(store, state)
        });
        Ok((result?.into_iter())
            .map(|p| flick_plugin::Published {
                module: p.module,
                name: p.name,
                data: p.data,
            })
            .collect())
    }

    fn expand(
        &self,
        block: &flick_plugin::Block,
        state: &[u8],
        source: &mut BlockSource,
    ) -> Result<flick_plugin::Arena, Failure> {
        let block = convert::to_block(block);
        let (result, back) = self.run(mem::take(source), |plugin, store| {
            plugin.call_expand(store, &block, state)
        });
        *source = back;
        match result {
            Ok(Ok(arena)) => Ok(convert::from_arena(arena)),
            Ok(Err(found)) => Err(Failure::Refused(
                found.into_iter().map(convert::from_diagnostic).collect(),
            )),
            Err(why) => Err(Failure::Broken(why)),
        }
    }

    fn transform(&self, program: &[u8]) -> Result<Vec<u8>, Failure> {
        let (result, _) = self.run(BlockSource::default(), |plugin, store| {
            plugin.call_transform(store, program)
        });
        match result {
            Ok(Ok(program)) => Ok(program),
            Ok(Err(found)) => Err(Failure::Refused(
                found.into_iter().map(convert::from_diagnostic).collect(),
            )),
            Err(why) => Err(Failure::Broken(why)),
        }
    }

    fn emit(
        &self,
        artifacts: &[flick_plugin::Artifact],
    ) -> Result<Vec<flick_plugin::Artifact>, Failure> {
        let given: Vec<_> = (artifacts.iter().cloned())
            .map(convert::to_artifact)
            .collect();
        let (result, _) = self.run(BlockSource::default(), |plugin, store| {
            plugin.call_emit(store, &given)
        });
        match result {
            Ok(Ok(written)) => Ok(written.into_iter().map(convert::from_artifact).collect()),
            Ok(Err(found)) => Err(Failure::Refused(
                found.into_iter().map(convert::from_diagnostic).collect(),
            )),
            Err(why) => Err(Failure::Broken(why)),
        }
    }

    fn load(&self, path: &str, bytes: &[u8]) -> Result<flick_plugin::Arena, Failure> {
        let (result, _) = self.run(BlockSource::default(), |plugin, store| {
            plugin.call_load(store, path, bytes)
        });
        match result {
            Ok(Ok(arena)) => Ok(convert::from_arena(arena)),
            Ok(Err(found)) => Err(Failure::Refused(
                found.into_iter().map(convert::from_diagnostic).collect(),
            )),
            Err(why) => Err(Failure::Broken(why)),
        }
    }

    fn complete(
        &self,
        block: &flick_plugin::Block,
        state: &[u8],
        offset: u32,
        member: bool,
        source: &mut BlockSource,
    ) -> Result<Vec<flick_plugin::Completion>, String> {
        let block = convert::to_block(block);
        let (result, back) = self.run(mem::take(source), |plugin, store| {
            plugin.call_complete(store, &block, state, offset, member)
        });
        *source = back;
        Ok(result?.into_iter().map(convert::from_completion).collect())
    }

    fn hover(
        &self,
        block: &flick_plugin::Block,
        state: &[u8],
        offset: u32,
        facts: &[flick_plugin::Fact],
    ) -> Result<Option<flick_plugin::Hover>, String> {
        let block = convert::to_block(block);
        let facts: Vec<_> = facts.iter().map(convert::to_fact).collect();
        let (result, _) = self.run(BlockSource::default(), |plugin, store| {
            plugin.call_hover(store, &block, state, offset, &facts)
        });
        Ok(result?.map(convert::from_hover))
    }

    fn highlight(
        &self,
        block: &flick_plugin::Block,
        state: &[u8],
    ) -> Result<Vec<flick_plugin::Highlight>, String> {
        let block = convert::to_block(block);
        let (result, _) = self.run(BlockSource::default(), |plugin, store| {
            plugin.call_highlight(store, &block, state)
        });
        Ok(result?.into_iter().map(convert::from_highlight).collect())
    }

    fn derive(
        &self,
        target: &flick_plugin::DeriveTarget,
        class: &str,
        args: Option<&flick_plugin::Block>,
        module: &[flick_plugin::DeriveTarget],
        state: &[u8],
        source: &mut BlockSource,
    ) -> Result<flick_plugin::Arena, Failure> {
        let target = convert::to_target(target);
        let args = args.map(convert::to_block);
        let module: Vec<_> = module.iter().map(convert::to_target).collect();
        let (result, back) = self.run(mem::take(source), |plugin, store| {
            plugin.call_derive(store, &target, class, args.as_ref(), &module, state)
        });
        *source = back;
        match result {
            Ok(Ok(arena)) => Ok(convert::from_arena(arena)),
            Ok(Err(found)) => Err(Failure::Refused(
                found.into_iter().map(convert::from_diagnostic).collect(),
            )),
            Err(why) => Err(Failure::Broken(why)),
        }
    }

    fn format(
        &self,
        block: &flick_plugin::Block,
        state: &[u8],
        source: &mut BlockSource,
    ) -> Result<Option<Vec<flick_plugin::Piece>>, String> {
        let block = convert::to_block(block);
        let (result, back) = self.run(mem::take(source), |plugin, store| {
            plugin.call_format(store, &block, state)
        });
        *source = back;
        Ok(result?.map(|pieces| pieces.into_iter().map(convert::from_piece).collect()))
    }

    fn check(
        &self,
        block: &flick_plugin::Block,
        state: &[u8],
        facts: &[flick_plugin::Fact],
    ) -> Result<Vec<flick_plugin::Diagnostic>, String> {
        let block = convert::to_block(block);
        let facts: Vec<_> = facts.iter().map(convert::to_fact).collect();
        let (result, _) = self.run(BlockSource::default(), |plugin, store| {
            plugin.call_check(store, &block, state, &facts)
        });
        Ok(result?.into_iter().map(convert::from_diagnostic).collect())
    }

    fn check_structure(
        &self,
        block: &flick_plugin::Block,
        facts: &flick_plugin::Structure,
    ) -> Result<Vec<flick_plugin::Diagnostic>, String> {
        let block = convert::to_block(block);
        let facts = convert::to_structure(facts);
        let (result, _) = self.run(BlockSource::default(), |plugin, store| {
            plugin.call_check_structure(store, &block, &facts)
        });
        Ok(result?.into_iter().map(convert::from_diagnostic).collect())
    }

    fn check_calls(
        &self,
        calls: &[flick_plugin::CallSite],
        state: &[u8],
    ) -> Result<Vec<flick_plugin::Diagnostic>, String> {
        let calls: Vec<_> = calls.iter().map(convert::to_call_site).collect();
        let (result, _) = self.run(BlockSource::default(), |plugin, store| {
            plugin.call_check_calls(store, &calls, state)
        });
        Ok(result?.into_iter().map(convert::from_diagnostic).collect())
    }

    fn project_facts(
        &self,
        facts: &flick_plugin::ModuleFacts,
    ) -> Result<Vec<flick_plugin::ProjectionFact>, String> {
        let facts = convert::to_module_facts(facts);
        let (result, _) = self.run(BlockSource::default(), |plugin, store| {
            plugin.call_project_facts(store, &facts)
        });
        Ok(result?
            .into_iter()
            .map(convert::from_projection_fact)
            .collect())
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod benchmark;
