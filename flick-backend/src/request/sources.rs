//! Validate source contents once per input, then check all IR byte spans.

use std::collections::BTreeMap;
use std::collections::btree_map::Entry;
use std::sync::Arc;
use std::{iter, str};

use flick_ir::{Binding, Expr, FileId, FileMap, ItemKind, Program, ProgramView, Span};

use crate::{BuildRequest, DeclaredInputs, InputKind, Inputs};

fn line_starts(text: &str) -> Result<Vec<u32>, String> {
    let lines: Result<Vec<u32>, _> = iter::once(0)
        .chain(text.match_indices('\n').map(|(i, _)| i + 1))
        .map(u32::try_from)
        .collect();
    lines.map_err(|_| "source exceeds the span address space".into())
}

pub(super) fn validate_declared<'a>(
    request: &BuildRequest,
    program_files: &[String],
    manifest: &BTreeMap<&str, InputKind>,
    declared: &'a DeclaredInputs,
) -> Result<Vec<&'a str>, String> {
    if request.sources.len() != program_files.len() {
        return Err("request sources differ from Program.files".into());
    }
    let mut contents = BTreeMap::new();
    let mut texts = Vec::with_capacity(request.sources.len());
    for (source, name) in request.sources.iter().zip(program_files) {
        if source.name != *name || manifest.get(source.input.as_str()) != Some(&InputKind::Source) {
            return Err("request source has no matching declared source input".into());
        }
        let (text, lines) = match contents.entry(&source.input) {
            Entry::Occupied(entry) => entry.into_mut(),
            Entry::Vacant(entry) => {
                let bytes = declared
                    .slice(&source.input)
                    .ok_or("declared source is unavailable")?;
                let text = str::from_utf8(bytes).map_err(|_| "request source is not UTF-8")?;
                entry.insert((text, line_starts(text)?))
            }
        };
        if *lines != source.line_starts {
            return Err("request source has an invalid line index".into());
        }
        texts.push(*text);
    }
    Ok(texts)
}

pub(super) fn validate(
    request: &BuildRequest,
    program_files: &[String],
    manifest: &BTreeMap<&str, InputKind>,
    inputs: &mut dyn Inputs,
) -> Result<Vec<Arc<String>>, String> {
    if request.sources.len() != program_files.len() {
        return Err("request sources differ from Program.files".into());
    }
    let mut contents = BTreeMap::new();
    let mut texts = Vec::with_capacity(request.sources.len());
    for (source, name) in request.sources.iter().zip(program_files) {
        if source.name != *name || manifest.get(source.input.as_str()) != Some(&InputKind::Source) {
            return Err("request source has no matching declared source input".into());
        }
        let (text, lines) = match contents.entry(&source.input) {
            Entry::Occupied(entry) => entry.into_mut(),
            Entry::Vacant(entry) => {
                let bytes = inputs
                    .read(&source.input)
                    .map_err(|_| "declared source is unavailable")?;
                let text = String::from_utf8(bytes).map_err(|_| "request source is not UTF-8")?;
                let lines = line_starts(&text)?;
                entry.insert((Arc::new(text), lines))
            }
        };
        if *lines != source.line_starts {
            return Err("request source has an invalid line index".into());
        }
        texts.push(text.clone());
    }
    Ok(texts)
}

fn valid(span: Span, texts: &[&str]) -> bool {
    span.start <= span.end
        && texts.get(span.file.index() as usize).is_some_and(|text| {
            text.is_char_boundary(span.start as usize) && text.is_char_boundary(span.end as usize)
        })
}

fn expression(expr: &Expr, files: &FileMap, texts: &[&str]) -> bool {
    if !valid(files.map_span(expr.span), texts) {
        return false;
    }
    let mut checked = true;
    expr.each_child(&mut |child| checked = checked && expression(child, files, texts));
    checked
}

/// Check every item, preamble, and expression byte span against its UTF-8 source.
pub fn validate_source_spans(program: &Program, texts: &[&str]) -> Result<(), String> {
    validate_source_spans_view(&program.as_view(), texts)
}

/// Check every item, preamble, and expression byte span of a borrowed
/// [`ProgramView`] against its UTF-8 source, applying each module's [`FileMap`].
pub fn validate_source_spans_view(program: &ProgramView<'_>, texts: &[&str]) -> Result<(), String> {
    for view in &program.modules {
        let module = view.module.read();
        let files = &view.files;
        for preamble in &module.preambles {
            if !valid(files.map_span(preamble.span), texts) {
                return Err("backend IR span is outside its source or splits UTF-8".into());
            }
        }
        for export in &module.exports.host {
            if !valid(files.map_span(export.span), texts) {
                return Err("backend IR span is outside its source or splits UTF-8".into());
            }
        }
        for item in &module.items {
            let mut checked = valid(files.map_span(item.span), texts);
            if let ItemKind::Foreign(foreign) = &item.kind {
                if let Binding::Inline(inline) = &foreign.binding {
                    checked = checked && valid(files.map_span(inline.span), texts);
                }
                for word in &foreign.adapter.words {
                    checked = checked && valid(files.map_span(word.span), texts);
                }
            }
            item.each_body(&mut |body| checked = checked && expression(body, files, texts));
            if !checked {
                return Err("backend IR span is outside its source or splits UTF-8".into());
            }
        }
    }
    Ok(())
}

/// Check every `inline_foreign` entry's source span against its UTF-8 source.
pub(super) fn validate_inline_spans(request: &BuildRequest, texts: &[&str]) -> Result<(), String> {
    for inline in &request.inline_foreign {
        let span = Span::new(
            FileId::new(inline.span.file),
            inline.span.start,
            inline.span.end,
        );
        if !valid(span, texts) {
            return Err("inline foreign span is outside its source or splits UTF-8".into());
        }
    }
    Ok(())
}

/// Check every `exports` entry's `@export` attribute span against its UTF-8 source.
pub(super) fn validate_export_spans(request: &BuildRequest, texts: &[&str]) -> Result<(), String> {
    for export in &request.exports {
        let span = Span::new(
            FileId::new(export.span.file),
            export.span.start,
            export.span.end,
        );
        if !valid(span, texts) {
            return Err("host export span is outside its source or splits UTF-8".into());
        }
    }
    Ok(())
}
