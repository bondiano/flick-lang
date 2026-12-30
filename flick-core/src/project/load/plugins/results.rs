//! What plugins gave, kept for the calls of a run and the runs after it:
//! in memory between the runs of an editor session, and by the host. A
//! compiler without projects on disk, the browser's, has neither: it asks
//! its plugins again and links no code that writes an answer or reads one.

#[cfg(feature = "native-project")]
use std::collections::{BTreeSet, HashMap};
#[cfg(not(feature = "native-project"))]
use std::marker::PhantomData;
#[cfg(feature = "native-project")]
use std::mem;
use std::sync::Arc;

use flick_plugin::{Arena, Block, DeriveTarget, PluginMetadata, Published};
#[cfg(feature = "native-project")]
use flick_plugin::{Place, VERSION};

#[cfg(feature = "native-project")]
use serde::de::DeserializeOwned;
#[cfg(feature = "native-project")]
use serde::{Deserialize, Serialize};

#[cfg(feature = "native-project")]
use super::cache::{KeptEntry, ResultEntries};
#[cfg(feature = "native-project")]
use crate::plugin::reach::Used;
use crate::plugin::source::BlockSource;
use crate::plugin::{Expander, Failure};
use crate::project::Host;
use crate::project::load::ModuleCache;

/// What a call gave, and what its plugin reached outside to give it.
#[cfg(feature = "native-project")]
#[derive(Serialize, Deserialize)]
struct Kept<T> {
    used: Vec<Used>,
    value: T,
}

/// What plugins gave for the calls of a run: those the last run kept in
/// memory first, then those the host saved, and the ones this run made.
pub(super) struct Results<'h> {
    #[cfg(feature = "native-project")]
    host: &'h dyn Host,
    #[cfg(feature = "native-project")]
    previous: ResultEntries,
    /// What this run used, for the next.
    #[cfg(feature = "native-project")]
    kept: ResultEntries,
    /// The packages whose blocks tell the blocks of other modules something:
    /// their plugin keeps a state of them or publishes names.
    #[cfg(feature = "native-project")]
    pub(super) telling: BTreeSet<String>,
    #[cfg(not(feature = "native-project"))]
    _host: PhantomData<&'h ()>,
}

impl<'h> Results<'h> {
    pub(super) fn new(host: &'h dyn Host, cache: Option<&mut ModuleCache>) -> Self {
        #[cfg(feature = "native-project")]
        {
            Self {
                host,
                previous: cache.map_or_default(|c| mem::take(&mut c.plugins.results)),
                kept: ResultEntries::default(),
                telling: BTreeSet::new(),
            }
        }
        #[cfg(not(feature = "native-project"))]
        {
            let _ = (host, cache);
            Self { _host: PhantomData }
        }
    }

    #[cfg_attr(
        not(feature = "native-project"),
        allow(clippy::unused_self, clippy::needless_pass_by_value)
    )]
    pub(super) fn finish(self, cache: Option<&mut ModuleCache>) {
        #[cfg(feature = "native-project")]
        if let Some(cache) = cache {
            cache.plugins.results = self.kept;
        }
        #[cfg(not(feature = "native-project"))]
        let _ = cache;
    }
}

#[cfg(feature = "native-project")]
impl Results<'_> {
    /// What `make` gives, or what the call `key` gave earlier while each
    /// answer its plugin reached is still the same. A call that reported
    /// anything is not kept: a kept one would not report it again.
    fn reached<T: Clone + Serialize + DeserializeOwned, E>(
        host: &dyn Host,
        previous: &mut HashMap<Vec<u8>, KeptEntry<T>>,
        kept: &mut HashMap<Vec<u8>, KeptEntry<T>>,
        key: Vec<u8>,
        source: &mut BlockSource,
        make: impl FnOnce(&mut BlockSource) -> Result<T, E>,
    ) -> Result<T, E> {
        if let Some(entry) = previous.remove(&key) {
            if source.still(&entry.used) {
                source.reach.used.clone_from(&entry.used);
                let value = entry.value.clone();
                kept.insert(key, entry);
                return Ok(value);
            }
        } else if let Some(entry) = kept.get(&key)
            && source.still(&entry.used)
        {
            source.reach.used.clone_from(&entry.used);
            return Ok(entry.value.clone());
        } else if let Some(entry) = host
            .cached(&key)
            .and_then(|v| serde_json::from_slice::<Kept<T>>(&v).ok())
            .filter(|k| source.still(&k.used))
        {
            source.reach.used.clone_from(&entry.used);
            let value = entry.value.clone();
            kept.insert(
                key,
                KeptEntry {
                    used: entry.used,
                    value: entry.value,
                },
            );
            return Ok(value);
        }
        let value = make(source)?;
        if source.diagnostics.is_empty() && source.reach.problems.is_empty() {
            let entry = Kept {
                used: source.reach.used.clone(),
                value: value.clone(),
            };
            if let Ok(bytes) = serde_json::to_vec(&entry) {
                host.save(&key, &bytes);
            }
            kept.insert(
                key,
                KeptEntry {
                    used: entry.used,
                    value: entry.value,
                },
            );
        }
        Ok(value)
    }

    fn reached_arena<E>(
        host: &dyn Host,
        previous: &mut HashMap<Vec<u8>, KeptEntry<Arc<Arena>>>,
        kept: &mut HashMap<Vec<u8>, KeptEntry<Arc<Arena>>>,
        key: Vec<u8>,
        source: &mut BlockSource,
        make: impl FnOnce(&mut BlockSource) -> Result<Arena, E>,
    ) -> Result<Arc<Arena>, E> {
        if let Some(entry) = previous.remove(&key) {
            if source.still(&entry.used) {
                source.reach.used.clone_from(&entry.used);
                let value = Arc::clone(&entry.value);
                kept.insert(key, entry);
                return Ok(value);
            }
        } else if let Some(entry) = kept.get(&key)
            && source.still(&entry.used)
        {
            source.reach.used.clone_from(&entry.used);
            return Ok(Arc::clone(&entry.value));
        } else if let Some(entry) = host
            .cached(&key)
            .and_then(|v| serde_json::from_slice::<Kept<Arena>>(&v).ok())
            .filter(|k| source.still(&k.used))
        {
            source.reach.used.clone_from(&entry.used);
            let value = Arc::new(entry.value);
            kept.insert(
                key,
                KeptEntry {
                    used: entry.used,
                    value: Arc::clone(&value),
                },
            );
            return Ok(value);
        }
        let value = make(source)?;
        let shared = Arc::new(value);
        if source.diagnostics.is_empty() && source.reach.problems.is_empty() {
            let disk = Kept {
                used: source.reach.used.clone(),
                value: shared.as_ref(),
            };
            if let Ok(bytes) = serde_json::to_vec(&disk) {
                host.save(&key, &bytes);
            }
            kept.insert(
                key,
                KeptEntry {
                    used: disk.used,
                    value: Arc::clone(&shared),
                },
            );
        }
        Ok(shared)
    }
}

impl Results<'_> {
    /// What `plugin` collects from `blocks`, keyed by what it reads of each
    /// in order: a state names the module of a block, so the same text in
    /// another module is collected again.
    #[cfg_attr(not(feature = "native-project"), allow(clippy::unused_self))]
    pub(super) fn collect(
        &mut self,
        plugin: &dyn Expander,
        blocks: &[Block],
        source: &mut BlockSource,
    ) -> Result<Vec<u8>, String> {
        #[cfg(feature = "native-project")]
        {
            let shown = blocks.iter().flat_map(|b| {
                [
                    b.head.as_bytes(),
                    b.text.as_bytes(),
                    b.docs.as_bytes(),
                    b.module.as_bytes(),
                    (b.signature.as_ref()).map_or(&[][..], |s| s.text.as_bytes()),
                    if b.place == Place::Declaration {
                        b"d"
                    } else {
                        b"e"
                    },
                ]
            });
            let id = [
                b"collect".as_slice(),
                VERSION.as_bytes(),
                plugin.id().as_bytes(),
            ];
            let key = key(id.into_iter().chain(shown));
            Self::reached(
                self.host,
                &mut self.previous.collect,
                &mut self.kept.collect,
                key,
                source,
                |source| plugin.collect(blocks, source),
            )
        }
        #[cfg(not(feature = "native-project"))]
        plugin.collect(blocks, source)
    }

    /// What `plugin` publishes of `state`, the state of a group.
    #[cfg_attr(not(feature = "native-project"), allow(clippy::unused_self))]
    pub(super) fn publish(
        &mut self,
        plugin: &dyn Expander,
        state: &[u8],
    ) -> Result<Vec<Published>, String> {
        #[cfg(feature = "native-project")]
        {
            let id = [
                b"publish".as_slice(),
                VERSION.as_bytes(),
                plugin.id().as_bytes(),
                state,
            ];
            Self::reached(
                self.host,
                &mut self.previous.publish,
                &mut self.kept.publish,
                key(id),
                &mut BlockSource::default(),
                |_| plugin.publish(state),
            )
        }
        #[cfg(not(feature = "native-project"))]
        plugin.publish(state)
    }

    /// The code `plugin` gives for `block`, keyed by the block's text, where
    /// its holes stand and the state collected.
    #[cfg_attr(not(feature = "native-project"), allow(clippy::unused_self))]
    pub(super) fn expand(
        &mut self,
        plugin: &dyn Expander,
        block: &Block,
        state: &[u8],
        source: &mut BlockSource,
    ) -> Result<Arc<Arena>, Failure> {
        #[cfg(feature = "native-project")]
        {
            let (column, indent) = source.layout();
            let (column, indent) = (column.to_le_bytes(), indent.to_le_bytes());
            let key = key([
                b"expand".as_slice(),
                VERSION.as_bytes(),
                plugin.id().as_bytes(),
                block.head.as_bytes(),
                block.text.as_bytes(),
                block.docs.as_bytes(),
                block.module.as_bytes(),
                (block.signature.as_ref()).map_or(&[][..], |s| s.text.as_bytes()),
                &[u8::from(block.place == Place::Declaration)],
                &column,
                &indent,
                state,
            ]);
            Self::reached_arena(
                self.host,
                &mut self.previous.arena,
                &mut self.kept.arena,
                key,
                source,
                |source| plugin.expand(block, state, source),
            )
        }
        #[cfg(not(feature = "native-project"))]
        plugin.expand(block, state, source).map(Arc::new)
    }
}

impl Results<'_> {
    /// The instance `plugin` derives of `class` for `target`, keyed as an
    /// expansion is, by everything the call reads.
    #[allow(clippy::too_many_arguments)]
    #[cfg_attr(not(feature = "native-project"), allow(clippy::unused_self))]
    pub(super) fn derive(
        &mut self,
        plugin: &dyn Expander,
        target: &DeriveTarget,
        class: &str,
        args: Option<&Block>,
        module: &[DeriveTarget],
        state: &[u8],
        source: &mut BlockSource,
    ) -> Result<Arc<Arena>, Failure> {
        #[cfg(feature = "native-project")]
        {
            let Ok(summary) = serde_json::to_vec(&(target, args, module)) else {
                return plugin
                    .derive(target, class, args, module, state, source)
                    .map(Arc::new);
            };
            let key = key([
                b"derive".as_slice(),
                VERSION.as_bytes(),
                plugin.id().as_bytes(),
                class.as_bytes(),
                &summary,
                state,
            ]);
            Self::reached_arena(
                self.host,
                &mut self.previous.arena,
                &mut self.kept.arena,
                key,
                source,
                |source| plugin.derive(target, class, args, module, state, source),
            )
        }
        #[cfg(not(feature = "native-project"))]
        plugin
            .derive(target, class, args, module, state, source)
            .map(Arc::new)
    }
}

/// Static metadata of `plugin`, cached by protocol version and plugin id so
/// repeated builds do not compile a WASM component just to inspect metadata.
pub(super) fn metadata(host: &dyn Host, plugin: &dyn Expander) -> Result<PluginMetadata, String> {
    #[cfg(feature = "native-project")]
    {
        let cache_key = key([
            b"metadata".as_slice(),
            VERSION.as_bytes(),
            plugin.id().as_bytes(),
        ]);
        if let Some(bytes) = host.cached(&cache_key)
            && let Ok(meta) = serde_json::from_slice::<PluginMetadata>(&bytes)
        {
            return Ok(meta);
        }
        let meta = plugin.metadata()?;
        if let Ok(bytes) = serde_json::to_vec(&meta) {
            host.save(&cache_key, &bytes);
        }
        Ok(meta)
    }
    #[cfg(not(feature = "native-project"))]
    {
        let _ = host;
        plugin.metadata()
    }
}

/// The parts, each after its length, as one key.
#[cfg(feature = "native-project")]
fn key<'a>(parts: impl IntoIterator<Item = &'a [u8]>) -> Vec<u8> {
    let mut out = Vec::new();
    for part in parts {
        let len = u64::try_from(part.len()).expect("a part fits in u64");
        out.extend_from_slice(&len.to_le_bytes());
        out.extend_from_slice(part);
    }
    out
}
