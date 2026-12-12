//! Extraction of [`SourceMetadata`] from checked modules and span rehydration for cached IR.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use flick_ir::{Expr, Item, ItemKind};

use super::error::MetadataError;
use super::types::{
    ByteRange, ExpansionProvenance, NodePath, SourceLocation, TextInputKind, TextObservation,
};
use super::{ModuleMetadataInput, SourceMetadata};
use crate::doc;
use crate::iface::{Decl, Entity, Namespace};
use crate::ir::identity::logical::{DefId, ModuleId, ModuleIdentity};
use crate::plugin::expansion::Expansion;
use crate::source::{FileId, SourceFile, Span};

impl SourceMetadata {
    /// Extracts declaration spans, executable node spans, doc comments, and expansion
    /// provenance from a checked module and its optional plugin [`Expansion`].
    pub fn extract(input: ModuleMetadataInput<'_>) -> Result<Self, MetadataError> {
        for observation in &input.text_observations {
            observation.validate()?;
        }

        let relative_path = input.key.relative_path().to_owned();
        let all_docs = doc::comments(&input.source_file.text);

        let mut decl_spans = BTreeMap::new();
        let mut node_spans = BTreeMap::new();
        let mut docs = BTreeMap::new();

        let exported_values = collect_interface_metadata(
            &input,
            &relative_path,
            &all_docs,
            &mut decl_spans,
            &mut docs,
        )?;
        collect_item_metadata(
            &input,
            &relative_path,
            &all_docs,
            &exported_values,
            &mut decl_spans,
            &mut node_spans,
            &mut docs,
        )?;

        let mut text_observations = input.text_observations;
        text_observations.sort();
        text_observations.dedup();

        let mut expansions = match input.expansion {
            Some(expansion) => extract_expansion_provenance(
                expansion,
                input.file,
                input.source_file,
                &relative_path,
                &text_observations,
            )?,
            None => Vec::new(),
        };
        expansions.sort();
        expansions.dedup();

        Ok(Self {
            key: input.key,
            decl_spans,
            node_spans,
            docs,
            expansions,
            text_observations,
        })
    }

    /// Re-attaches spans from `self` onto a semantically reused IR [`Item`].
    ///
    /// Returns `true` when the item's declaration span and every expression node in its
    /// body were matched and updated to `file`; returns `false` if any node was missing.
    pub fn rehydrate_item_spans(&self, owner: &DefId, item: &mut Item, file: FileId) -> bool {
        let Some(decl_loc) = self.decl_spans.get(owner) else {
            return false;
        };
        item.span = decl_loc.to_span(file);
        match &mut item.kind {
            ItemKind::Value { body, .. } => {
                rehydrate_expr_spans(owner, &[], body, file, &self.node_spans)
            }
            ItemKind::Foreign(foreign) => match &mut foreign.catch {
                Some(catch) => rehydrate_expr_spans(owner, &[], catch, file, &self.node_spans),
                None => true,
            },
            ItemKind::Service { .. } => true,
            ItemKind::Destructure { .. } | ItemKind::Constructor(_) | ItemKind::Instance { .. } => {
                false
            }
        }
    }
}

fn collect_interface_metadata(
    input: &ModuleMetadataInput<'_>,
    relative_path: &str,
    all_docs: &HashMap<String, String>,
    decl_spans: &mut BTreeMap<DefId, SourceLocation>,
    docs: &mut BTreeMap<DefId, String>,
) -> Result<BTreeMap<String, DefId>, MetadataError> {
    let mut exported_values = BTreeMap::new();
    for export in &input.interface.exports {
        if export.entity.module != input.interface.module {
            continue;
        }
        let Some(def_id) = DefId::from_export(export, input.provenance) else {
            continue;
        };
        if export.entity.namespace == Namespace::Value {
            exported_values.insert(export.entity.name.clone(), def_id.clone());
        }
        if let Some([start, end]) = export.at {
            let span = normalize_span(Span::new(input.file, start, end), input.expansion);
            let loc = SourceLocation::from_source_file(relative_path, input.source_file, span)?;
            decl_spans.insert(def_id.clone(), loc);
        }
        let is_punned_constructor = export.entity.namespace == Namespace::Constructor
            && export.parent.as_deref() == Some(export.entity.name.as_str());
        if !is_punned_constructor
            && let Some(comment) = input
                .interface
                .docs
                .get(&export.entity.name)
                .or_else(|| all_docs.get(&export.entity.name))
        {
            docs.insert(def_id, comment.clone());
        }
    }
    Ok(exported_values)
}

fn collect_item_metadata(
    input: &ModuleMetadataInput<'_>,
    relative_path: &str,
    all_docs: &HashMap<String, String>,
    exported_values: &BTreeMap<String, DefId>,
    decl_spans: &mut BTreeMap<DefId, SourceLocation>,
    node_spans: &mut BTreeMap<NodePath, SourceLocation>,
    docs: &mut BTreeMap<DefId, String>,
) -> Result<(), MetadataError> {
    for item in &input.module.items {
        let Some((def_id, item_name)) =
            item_def_id(item, &input.module.name, input.provenance, exported_values)
        else {
            continue;
        };
        if item.span.file == input.file {
            let span = normalize_span(item.span, input.expansion);
            let loc = SourceLocation::from_source_file(relative_path, input.source_file, span)?;
            // Prefer the IR item span for lowered definitions so span rehydration
            // restores exact backend/source-map marks.
            decl_spans.insert(def_id.clone(), loc);
        }
        if let Some(name) = item_name
            && !docs.contains_key(&def_id)
            && let Some(comment) = all_docs.get(name)
        {
            docs.insert(def_id.clone(), comment.clone());
        }
        match &item.kind {
            ItemKind::Value { body, .. } => collect_expr_spans(
                &def_id,
                body,
                input.file,
                input.source_file,
                relative_path,
                input.expansion,
                node_spans,
            )?,
            ItemKind::Foreign(foreign) => {
                if let Some(catch) = &foreign.catch {
                    collect_expr_spans(
                        &def_id,
                        catch,
                        input.file,
                        input.source_file,
                        relative_path,
                        input.expansion,
                        node_spans,
                    )?;
                }
            }
            ItemKind::Destructure { .. }
            | ItemKind::Constructor(_)
            | ItemKind::Service { .. }
            | ItemKind::Instance { .. } => {}
        }
    }
    Ok(())
}

fn normalize_span(span: Span, expansion: Option<&Expansion>) -> Span {
    expansion.map_or(span, |exp| exp.place(span))
}

fn item_def_id<'a>(
    item: &'a Item,
    module_name: &str,
    provenance: &BTreeMap<String, ModuleIdentity>,
    exported_values: &BTreeMap<String, DefId>,
) -> Option<(DefId, Option<&'a str>)> {
    let (name, namespace, decl) = match &item.kind {
        ItemKind::Value { name, .. } => (name.as_str(), Namespace::Value, Decl::Let),
        ItemKind::Foreign(foreign) => (foreign.name.as_str(), Namespace::Value, Decl::Foreign),
        ItemKind::Service { name, .. } => (name.as_str(), Namespace::Type, Decl::Service),
        ItemKind::Destructure { .. } | ItemKind::Constructor(_) | ItemKind::Instance { .. } => {
            return None;
        }
    };
    if namespace == Namespace::Value
        && let Some(def_id) = exported_values.get(name)
    {
        return Some((def_id.clone(), Some(name)));
    }
    let (definition, application): (&ModuleId, Option<ModuleId>) =
        match provenance.get(module_name)? {
            ModuleIdentity::Source(id) if id.name == module_name => (id, None),
            ModuleIdentity::Source(_) => return None,
            ModuleIdentity::Application { template, site } => (template, Some(site.clone())),
        };
    let entity = Entity {
        module: definition.name.clone(),
        namespace,
        name: name.to_owned(),
    };
    let def_id = DefId::try_new(definition.package.clone(), entity, decl, application)?;
    Some((def_id, Some(name)))
}

fn collect_expr_spans(
    owner: &DefId,
    root: &Expr,
    file: FileId,
    source_file: &SourceFile,
    relative_path: &str,
    expansion: Option<&Expansion>,
    out: &mut BTreeMap<NodePath, SourceLocation>,
) -> Result<(), MetadataError> {
    let mut stack: Vec<(Vec<u32>, &Expr)> = vec![(Vec::new(), root)];
    while let Some((steps, expr)) = stack.pop() {
        if expr.span.file == file {
            let span = normalize_span(expr.span, expansion);
            let loc = SourceLocation::from_source_file(relative_path, source_file, span)?;
            out.insert(NodePath::new(owner.clone(), steps.clone()), loc);
        }
        let mut children: Vec<(u32, &Expr)> = Vec::new();
        let mut index = 0_u32;
        expr.each_child(&mut |child| {
            children.push((index, child));
            index = index.checked_add(1).expect("child index fits in u32");
        });
        for (child_idx, child) in children.into_iter().rev() {
            let mut child_steps = Vec::with_capacity(steps.len() + 1);
            child_steps.extend_from_slice(&steps);
            child_steps.push(child_idx);
            stack.push((child_steps, child));
        }
    }
    Ok(())
}

fn rehydrate_expr_spans(
    owner: &DefId,
    steps: &[u32],
    expr: &mut Expr,
    file: FileId,
    node_spans: &BTreeMap<NodePath, SourceLocation>,
) -> bool {
    let path = NodePath::new(owner.clone(), steps.to_vec());
    let Some(loc) = node_spans.get(&path) else {
        return false;
    };
    expr.span = loc.to_span(file);
    let mut all_matched = true;
    let mut index = 0_u32;
    expr.each_child_mut(&mut |child| {
        let mut child_steps = Vec::with_capacity(steps.len() + 1);
        child_steps.extend_from_slice(steps);
        child_steps.push(index);
        index = index.checked_add(1).expect("child index fits in u32");
        if !rehydrate_expr_spans(owner, &child_steps, child, file, node_spans) {
            all_matched = false;
        }
    });
    all_matched
}

fn extract_expansion_provenance(
    expansion: &Expansion,
    file: FileId,
    source_file: &SourceFile,
    relative_path: &str,
    text_observations: &[TextObservation],
) -> Result<Vec<ExpansionProvenance>, MetadataError> {
    let mut observed_by_plugin: BTreeMap<&str, BTreeSet<TextInputKind>> = BTreeMap::new();
    for obs in text_observations {
        observed_by_plugin
            .entry(obs.plugin_id.as_str())
            .or_default()
            .extend(obs.kinds.iter().copied());
    }

    let mut out = Vec::new();
    for block in expansion.shown() {
        let origin_span = Span::new(file, block.range.0, block.range.1);
        let origin = SourceLocation::from_source_file(relative_path, source_file, origin_span)?;
        let observed_kinds = observed_by_plugin
            .get(block.plugin.as_str())
            .cloned()
            .unwrap_or_default();

        // `standing_for` returns generated ranges outermost-first for this block's origin.
        // Coalesce strictly nested ranges pointing to the same block origin.
        let mut outermost: Vec<(u32, u32)> = Vec::new();
        for range in expansion.standing_for(block.range) {
            let contained = outermost.iter().any(|&(s, e)| s <= range.0 && range.1 <= e);
            if !contained {
                outermost.push(range);
            }
        }

        if outermost.is_empty() {
            // Fall back to generated top-level CST nodes placed within this block.
            for node in expansion.tree.nodes() {
                let range = node.range();
                if range.0 >= expansion.len && range.1 > range.0 {
                    let placed = expansion.place(Span::new(file, range.0, range.1));
                    if placed.start >= block.range.0
                        && placed.end <= block.range.1
                        && !outermost.iter().any(|&(s, e)| s <= range.0 && range.1 <= e)
                    {
                        outermost.push(range);
                    }
                }
            }
        }

        for (gen_start, gen_end) in outermost {
            out.push(ExpansionProvenance::new(
                block.plugin.clone(),
                ByteRange::new(gen_start, gen_end)?,
                origin.clone(),
                observed_kinds.iter().copied(),
            )?);
        }
    }
    Ok(out)
}
