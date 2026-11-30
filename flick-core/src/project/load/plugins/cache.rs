//! In-memory plugin caches reused across runs of an editor session.
//!
//! Keeps decoded plugin results (avoiding JSON round-trips between runs),
//! nested plugin blocks discovered inside block holes, and built module
//! [`Expansion`] values keyed by the unchanged [`Parse`] and block inputs.

#[cfg(feature = "native-project")]
use std::collections::{HashMap, HashSet};
#[cfg(feature = "native-project")]
use std::path::{Path, PathBuf};
use std::sync::Arc;

use flick_plugin::Hole;
#[cfg(feature = "native-project")]
use flick_plugin::{Arena, Place, Published, Span as PluginSpan};

use super::super::{Loaded, ModuleCache};
use crate::diagnostics::Diagnostic;
use crate::plugin::blocks_under;
use crate::plugin::expansion::{Expanded, Expansion};
#[cfg(feature = "native-project")]
use crate::plugin::reach::Used;
use crate::plugin::source::BlockSource;
#[cfg(feature = "native-project")]
use crate::source::FileId;
#[cfg(feature = "native-project")]
use crate::syntax::Parse;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;

#[cfg(feature = "native-project")]
pub(super) struct KeptEntry<T> {
    pub used: Vec<Used>,
    pub value: T,
}

#[cfg(feature = "native-project")]
#[derive(Default)]
pub(super) struct ResultEntries {
    pub collect: HashMap<Vec<u8>, KeptEntry<Vec<u8>>>,
    pub publish: HashMap<Vec<u8>, KeptEntry<Vec<Published>>>,
    pub arena: HashMap<Vec<u8>, KeptEntry<Arc<Arena>>>,
}

#[cfg(feature = "native-project")]
#[derive(PartialEq, Eq)]
struct ExpansionBlockKey {
    node_range: (u32, u32),
    rendered_text: String,
    rendered_origins: Vec<((u32, u32), PluginSpan)>,
    rendered_holes: Vec<(u32, Hole)>,
    plugin: String,
    plugin_id: String,
    keep: bool,
    whole: (u32, u32),
    frame: (u32, u32),
    place: Place,
    foreign: bool,
    signature: Option<(u32, u32)>,
    used: Vec<Used>,
}

#[cfg(feature = "native-project")]
struct CachedExpansion {
    file: FileId,
    parse: Arc<Parse>,
    blocks: Vec<ExpansionBlockKey>,
    expansion: Option<Arc<Expansion>>,
    diagnostics: Vec<Diagnostic>,
}

#[cfg(feature = "native-project")]
struct CachedHoleBlocks {
    file: FileId,
    parse: Arc<Parse>,
    blocks: Vec<Node>,
}

/// What an editor session keeps of plugin calls and module expansions across runs.
#[cfg(feature = "native-project")]
#[derive(Default)]
pub(crate) struct PluginCache {
    pub(super) results: ResultEntries,
    expansions: HashMap<PathBuf, CachedExpansion>,
    hole_blocks: HashMap<(PathBuf, u32, u32, Hole), CachedHoleBlocks>,
}

#[cfg(feature = "native-project")]
impl PluginCache {
    /// Drops cached expansions and hole scans for modules no longer loaded.
    pub(crate) fn retain_loaded(&mut self, paths: &HashSet<&Path>) {
        self.expansions
            .retain(|path, _| paths.contains(path.as_path()));
        self.hole_blocks
            .retain(|(path, _, _, _), _| paths.contains(path.as_path()));
    }

    /// Returns the nested plugin block nodes inside `holes` of `source`,
    /// reusing the cached scan while `file` and `parse` are unchanged.
    pub(super) fn nested_blocks(
        &mut self,
        path: &Path,
        file: FileId,
        parse: &Arc<Parse>,
        source: &BlockSource,
        holes: &[(u32, Hole)],
    ) -> Vec<Node> {
        let mut out = Vec::new();
        let frame_start = source.start();
        let frame_end = source.end();
        for &(_, hole) in holes {
            let key = (path.to_path_buf(), frame_start, frame_end, hole);
            if let Some(entry) = self.hole_blocks.get(&key)
                && entry.file == file
                && Arc::ptr_eq(&entry.parse, parse)
            {
                out.extend(entry.blocks.iter().cloned());
                continue;
            }
            let found = scan_hole_blocks(source, hole);
            out.extend(found.iter().cloned());
            self.hole_blocks.insert(
                key,
                CachedHoleBlocks {
                    file,
                    parse: Arc::clone(parse),
                    blocks: found,
                },
            );
        }
        out
    }

    /// Builds or reuses the [`Expansion`] of the module at `path`, skipping
    /// splicing and re-parsing when `file`, `parse`, and every rendered block
    /// input match the previous run.
    pub(super) fn build_expansion(
        &mut self,
        path: &Path,
        file: FileId,
        parse: &Arc<Parse>,
        text: &str,
        blocks: Vec<Expanded>,
    ) -> (Option<Arc<Expansion>>, Vec<Diagnostic>) {
        let keys: Vec<ExpansionBlockKey> = blocks.iter().map(block_key).collect();
        if let Some(entry) = self.expansions.get(path)
            && entry.file == file
            && Arc::ptr_eq(&entry.parse, parse)
            && entry.blocks == keys
        {
            return (entry.expansion.clone(), entry.diagnostics.clone());
        }
        let (expansion, diagnostics) = Expansion::build(text, file, &parse.tree, blocks);
        let expansion = expansion.map(Arc::new);
        self.expansions.insert(
            path.to_path_buf(),
            CachedExpansion {
                file,
                parse: Arc::clone(parse),
                blocks: keys,
                expansion: expansion.clone(),
                diagnostics: diagnostics.clone(),
            },
        );
        (expansion, diagnostics)
    }
}

#[cfg(feature = "native-project")]
fn block_key(block: &Expanded) -> ExpansionBlockKey {
    ExpansionBlockKey {
        node_range: block.node.range(),
        rendered_text: block.rendered.text.clone(),
        rendered_origins: block.rendered.origins.clone(),
        rendered_holes: block.rendered.holes.clone(),
        plugin: block.plugin.clone(),
        plugin_id: block.plugin_id.clone(),
        keep: block.keep,
        whole: block.whole,
        frame: (block.source.start(), block.source.end()),
        place: block.source.place(),
        foreign: block.source.foreign(),
        signature: block.source.signature(),
        used: block.source.reach.used.clone(),
    }
}

#[cfg(feature = "native-project")]
fn scan_hole_blocks(source: &BlockSource, hole: Hole) -> Vec<Node> {
    let Some(tree) = source.hole_tree(hole) else {
        return Vec::new();
    };
    if matches!(tree.kind, K::PluginExpr | K::PluginDecl) {
        return vec![tree];
    }
    let mut blocks = Vec::new();
    blocks_under(&tree, &mut blocks);
    blocks.into_iter().cloned().collect()
}

/// Returns the nested plugin block nodes inside `holes` of `source`,
/// consulting the in-memory `PluginCache` when available.
pub(super) fn nested_blocks_for(
    cache: Option<&mut ModuleCache>,
    module: &Loaded,
    source: &BlockSource,
    holes: &[(u32, Hole)],
) -> Vec<Node> {
    #[cfg(feature = "native-project")]
    if let Some(cache) = cache {
        return cache.plugins.nested_blocks(
            &module.path,
            module.file,
            &module.parse,
            source,
            holes,
        );
    }
    #[cfg(not(feature = "native-project"))]
    let _ = (cache, module);
    let mut out = Vec::new();
    for &(_, hole) in holes {
        let Some(tree) = source.hole_tree(hole) else {
            continue;
        };
        if matches!(tree.kind, K::PluginExpr | K::PluginDecl) {
            out.push(tree);
        } else {
            let mut blocks = Vec::new();
            blocks_under(&tree, &mut blocks);
            out.extend(blocks.into_iter().cloned());
        }
    }
    out
}

/// Builds or reuses the [`Expansion`] of `module` from its sorted `blocks`.
#[cfg_attr(not(feature = "native-project"), allow(clippy::needless_pass_by_value))]
pub(super) fn build_module_expansion(
    cache: Option<&mut ModuleCache>,
    module: &Loaded,
    text: &str,
    blocks: Vec<Expanded>,
) -> (Option<Arc<Expansion>>, Vec<Diagnostic>) {
    #[cfg(feature = "native-project")]
    if let Some(cache) = cache {
        return cache.plugins.build_expansion(
            &module.path,
            module.file,
            &module.parse,
            text,
            blocks,
        );
    }
    #[cfg(not(feature = "native-project"))]
    let _ = cache;
    let (expansion, failed) = Expansion::build(text, module.file, &module.parse.tree, blocks);
    (expansion.map(Arc::new), failed)
}
