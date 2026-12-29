//! Shared-metadata merging, header validation, and `no <word>` opt-outs for
//! grouped `foreign` blocks (`#2284`).

use std::collections::BTreeSet;

use super::{
    BackendAdapter, Checker, ForeignBackendSpec, ForeignInfo, PendingForeign, Retention,
    core_foreign_meta, plain_string_literal,
};
use crate::diagnostics::{Code, Diagnostic, codes};
use crate::source::Span;
use crate::syntax::cst::{Node, Token, foreign_group_mode, foreign_words};
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::literal;
use crate::types::ty::Type;
use flick_ir::AdapterArg;

/// Core metadata words where a single entry can have at most one value and a
/// per-entry occurrence overrides an inherited group value.
const SINGLE_CORE_META: &[&str] = &["arity", "retention", "reviewed", "catch"];

fn meta_items(owner: &Node) -> impl Iterator<Item = &Node> {
    owner
        .nodes()
        .filter(|n| n.kind == K::ForeignMeta)
        .flat_map(Node::nodes)
        .filter(|item| item.kind == K::MetaItem)
}

fn item_word<'a>(item: &Node, text: &'a str) -> Option<(Token, &'a str)> {
    let tok = item.child_tokens().find(|t| t.kind == K::Ident)?;
    Some((tok, tok.text(text)))
}

fn arg_word<'a>(args: &[&Node], i: usize, text: &'a str) -> Option<&'a str> {
    args.get(i).map(|n| {
        let (start, end) = n.range();
        text[start as usize..end as usize].trim()
    })
}

fn span_contains(outer: Span, inner: Span) -> bool {
    outer.file == inner.file && outer.start <= inner.start && inner.end <= outer.end
}

impl Checker<'_> {
    /// Validates the shared `ForeignMeta` header of a `ForeignGroup` once per
    /// block so unknown words, malformed args, or duplicate header items are
    /// reported once even when the group has zero or many entries.
    pub(in crate::types) fn check_foreign_group_header(&mut self, group: &Node) {
        let spec = self.options.foreign_backend.clone();
        let mut seen_core: BTreeSet<&str> = BTreeSet::new();
        let mut seen_backend: BTreeSet<String> = BTreeSet::new();
        let mut dummy_words = Vec::new();
        for item in meta_items(group) {
            let Some((name_tok, word)) = item_word(item, self.text) else {
                continue;
            };
            let args: Vec<&Node> = item.nodes().collect();
            if word == "no" {
                self.bad_meta(
                    item,
                    "`no` opt-out is only valid on an entry inside a grouped `foreign` block",
                );
                continue;
            }
            if SINGLE_CORE_META.contains(&word) && !seen_core.insert(word) {
                self.bad_meta(item, &format!("duplicate foreign metadata `{word}`"));
                continue;
            }
            match word {
                "arity" => {
                    if arg_word(&args, 0, self.text)
                        .and_then(|w| w.parse::<usize>().ok())
                        .is_none()
                    {
                        self.bad_meta(item, "`arity` takes a non-negative argument count");
                    }
                }
                "reviewed" => {
                    if args
                        .first()
                        .and_then(|n| plain_string_literal(self.text, n))
                        .is_none()
                    {
                        self.bad_meta(
                            item,
                            "`reviewed` takes the package and fingerprint the binding was checked against, as a string",
                        );
                    }
                }
                "nullable" | "passes" => {}
                "optional" => {
                    if arg_word(&args, 0, self.text)
                        .and_then(|w| w.parse::<usize>().ok())
                        .is_none()
                    {
                        self.bad_meta(
                            item,
                            "`optional` takes the position of an `Option` argument, from 0",
                        );
                    }
                }
                "owned" => {
                    if arg_word(&args, 0, self.text)
                        .and_then(|w| w.parse::<usize>().ok())
                        .is_none()
                    {
                        self.bad_meta(item, "`owned` takes the position of an argument, from 0");
                    }
                }
                "retention" => {
                    if !matches!(arg_word(&args, 0, self.text), Some("call" | "owner")) {
                        self.bad_meta(item, "write `retention call` or `retention owner`");
                    }
                }
                "catch" => match args.first() {
                    Some(mapping) => {
                        let _ = self.infer_catch_mapping(mapping, &spec);
                    }
                    None => self.bad_meta(
                        item,
                        "`catch` takes the function that maps a JS exception to an error",
                    ),
                },
                other => {
                    self.read_backend_meta_item_with_spec(
                        item,
                        name_tok,
                        other,
                        &args,
                        &spec,
                        &mut seen_backend,
                        &mut dummy_words,
                    );
                }
            }
        }
    }

    /// Reads merged metadata for a `ForeignEntry` inside `group`: valid shared
    /// header items are inherited first, then entry-level items override
    /// single-valued words, merge multi-valued words, or opt out via `no <word>`.
    #[allow(clippy::too_many_lines)]
    pub(super) fn read_meta_grouped(
        &mut self,
        entry: &Node,
        group: &Node,
        scheme: &Type,
    ) -> PendingForeign {
        let mut pending = PendingForeign {
            decl: entry.clone(),
            group: Some(group.clone()),
            scheme: scheme.clone(),
            info: ForeignInfo::default(),
            retention: None,
            arity: Vec::new(),
            catch: Vec::new(),
            span: self.span(entry),
            name: super::super::toplevel::foreign_name(entry, self.text)
                .unwrap_or_default()
                .into(),
            unknown: None,
            native_override: None,
        };
        let spec = self.options.foreign_backend.clone();
        self.apply_group_header_meta(group, &spec, &mut pending);
        self.apply_entry_meta(entry, group, &spec, &mut pending);
        pending
    }

    fn apply_group_header_meta(
        &mut self,
        group: &Node,
        spec: &ForeignBackendSpec,
        pending: &mut PendingForeign,
    ) {
        let mut seen_core: BTreeSet<&str> = BTreeSet::new();
        let mut seen_backend: BTreeSet<String> = BTreeSet::new();
        for item in meta_items(group) {
            let Some((_, word)) = item_word(item, self.text) else {
                continue;
            };
            if word == "no" {
                continue;
            }
            if SINGLE_CORE_META.contains(&word) && !seen_core.insert(word) {
                continue;
            }
            let args: Vec<&Node> = item.nodes().collect();
            let number = |i: usize| arg_word(&args, i, self.text).and_then(|w| w.parse().ok());
            match word {
                "arity" => {
                    let parsed = number(0);
                    if parsed.is_some() {
                        pending.info.arity = parsed;
                        pending.arity.push((item.clone(), parsed));
                    }
                }
                "reviewed" => {
                    if let Some(raw) = args
                        .first()
                        .and_then(|n| plain_string_literal(self.text, n))
                    {
                        pending.info.adapter.words.push(BackendAdapter {
                            name: "reviewed".to_owned(),
                            args: vec![AdapterArg::String(literal::string_value(raw))],
                            span: self.span(item),
                        });
                    }
                }
                "nullable" => pending.info.adapter.result.nullable = true,
                "optional" => {
                    if let Some(i) = number(0) {
                        pending.info.adapter.optional.push(i);
                    }
                }
                "owned" => {
                    if let Some(i) = number(0) {
                        pending.info.adapter.owned.push(i);
                    }
                }
                "passes" => {}
                "retention" => match arg_word(&args, 0, self.text) {
                    Some("call") => pending.retention = Some(Retention::Call),
                    Some("owner") => pending.retention = Some(Retention::Owner),
                    _ => {}
                },
                "catch" => {
                    if let Some(mapping) = args.first() {
                        // Header type errors were already diagnosed once in
                        // `check_foreign_group_header`; suppress duplicate
                        // diagnostics on the shared header span here.
                        let before = self.diagnostics.len();
                        let error = self.infer_catch_mapping(mapping, spec);
                        self.diagnostics.truncate(before);
                        pending
                            .catch
                            .push((item.clone(), (*mapping).clone(), error));
                        pending.info.catch = Some(mapping.range());
                    }
                }
                other => {
                    if let Some(adapter_spec) = spec.adapter_form(other, args.len()).cloned() {
                        if !adapter_spec.repeatable
                            && !seen_backend.insert(adapter_spec.name.clone())
                        {
                            continue;
                        }
                        let before = self.diagnostics.len();
                        let parsed = self.parse_backend_adapter(item, &adapter_spec, &args);
                        self.diagnostics.truncate(before);
                        if let Some(parsed) = parsed {
                            pending.info.adapter.words.push(parsed);
                        }
                    }
                }
            }
        }
    }

    #[allow(clippy::too_many_lines)]
    fn apply_entry_meta(
        &mut self,
        entry: &Node,
        group: &Node,
        spec: &ForeignBackendSpec,
        pending: &mut PendingForeign,
    ) {
        let mode_tok = foreign_words(entry).0.or_else(|| foreign_group_mode(group));
        let pure = mode_tok.is_some_and(|w| w.text(self.text) == "pure");
        let mut seen_core: BTreeSet<&str> = BTreeSet::new();
        let mut seen_backend: BTreeSet<String> = BTreeSet::new();
        for item in meta_items(entry) {
            let Some((name_tok, word)) = item_word(item, self.text) else {
                continue;
            };
            let args: Vec<&Node> = item.nodes().collect();
            if word == "no" {
                self.apply_no_opt_out(item, &args, spec, pending);
                continue;
            }
            if SINGLE_CORE_META.contains(&word) && !seen_core.insert(word) {
                self.bad_meta(item, &format!("duplicate foreign metadata `{word}`"));
                continue;
            }
            let number = |i: usize| arg_word(&args, i, self.text).and_then(|w| w.parse().ok());
            match word {
                "arity" => {
                    pending.arity.clear();
                    pending.info.arity = number(0);
                    pending.arity.push((item.clone(), pending.info.arity));
                }
                "reviewed" => {
                    pending.info.adapter.words.retain(|w| w.name != "reviewed");
                    match args.first().and_then(|n| plain_string_literal(self.text, n)) {
                        Some(raw) => {
                            pending.info.adapter.words.push(BackendAdapter {
                                name: "reviewed".to_owned(),
                                args: vec![AdapterArg::String(literal::string_value(raw))],
                                span: self.span(item),
                            });
                        }
                        None => self.bad_meta(
                            item,
                            "`reviewed` takes the package and fingerprint the binding was checked against, as a string",
                        ),
                    }
                }
                "nullable" => pending.info.adapter.result.nullable = true,
                "optional" => match number(0) {
                    Some(i) => pending.info.adapter.optional.push(i),
                    None => self.bad_meta(
                        item,
                        "`optional` takes the position of an `Option` argument, from 0",
                    ),
                },
                "owned" => match number(0) {
                    Some(i) => pending.info.adapter.owned.push(i),
                    None => {
                        self.bad_meta(item, "`owned` takes the position of an argument, from 0");
                    }
                },
                "passes" => {}
                "retention" => match arg_word(&args, 0, self.text) {
                    Some("call") => pending.retention = Some(Retention::Call),
                    Some("owner") => pending.retention = Some(Retention::Owner),
                    _ => self.bad_meta(item, "write `retention call` or `retention owner`"),
                },
                "catch" => {
                    pending.catch.clear();
                    pending.info.catch = None;
                    match args.first() {
                        Some(mapping) if !pure => {
                            let error = self.infer_catch_mapping(mapping, spec);
                            pending
                                .catch
                                .push((item.clone(), (*mapping).clone(), error));
                            pending.info.catch = Some(mapping.range());
                        }
                        Some(_) => self.bad_meta(
                            item,
                            "a `foreign pure` call cannot throw: `catch` needs another mode",
                        ),
                        None => self.bad_meta(
                            item,
                            "`catch` takes the function that maps a JS exception to an error",
                        ),
                    }
                }
                other => {
                    if let Some(adapter_spec) = spec.adapter_form(other, args.len()).cloned() {
                        if !adapter_spec.repeatable {
                            if !seen_backend.insert(adapter_spec.name.clone()) {
                                self.bad_meta(
                                    item,
                                    &format!("duplicate foreign metadata `{other}`"),
                                );
                                continue;
                            }
                            // Entry-level single-valued adapter overrides inherited block value.
                            pending
                                .info
                                .adapter
                                .words
                                .retain(|w| w.name != adapter_spec.name);
                        }
                        if let Some(parsed) = self.parse_backend_adapter(item, &adapter_spec, &args)
                        {
                            pending.info.adapter.words.push(parsed);
                        }
                    } else if self.options.validate_foreign_metadata {
                        let expected = spec.all_foreign_words();
                        self.error(
                            codes::S011,
                            self.token_span(name_tok),
                            format!(
                                "unknown foreign metadata `{other}`; expected one of: {}",
                                expected.join(", ")
                            ),
                        );
                    }
                }
            }
        }
    }

    fn apply_no_opt_out(
        &mut self,
        item: &Node,
        args: &[&Node],
        spec: &ForeignBackendSpec,
        pending: &mut PendingForeign,
    ) {
        if args.len() != 1 {
            self.bad_meta(
                item,
                "`no` takes one metadata word to opt out of, such as `no catch` or `no cancel`",
            );
            return;
        }
        let Some(target) = arg_word(args, 0, self.text) else {
            self.bad_meta(
                item,
                "`no` takes one metadata word to opt out of, such as `no catch` or `no cancel`",
            );
            return;
        };
        match target {
            "catch" => {
                pending.info.catch = None;
                pending.catch.clear();
            }
            "arity" => {
                pending.info.arity = None;
                pending.arity.clear();
            }
            "retention" => {
                pending.retention = None;
            }
            "nullable" => {
                pending.info.adapter.result.nullable = false;
            }
            "reviewed" => {
                pending.info.adapter.words.retain(|w| w.name != "reviewed");
            }
            other if spec.adapter(other).is_some_and(|a| !a.repeatable) => {
                pending.info.adapter.words.retain(|w| w.name != other);
            }
            other if core_foreign_meta(other).is_some() || spec.adapter(other).is_some() => {
                self.bad_meta(
                    item,
                    &format!("`{other}` is per-argument/repeatable metadata and cannot be opted out with `no`"),
                );
            }
            other => {
                self.bad_meta(
                    item,
                    &format!("unknown foreign metadata `{other}` after `no`"),
                );
            }
        }
    }

    /// Reports a foreign metadata error for `item`, attributing it to
    /// `entry_span` with a related note on `item` when `item` was inherited
    /// from an enclosing `ForeignGroup` header.
    pub(in crate::types) fn report_meta_for_entry(
        &mut self,
        code: Code,
        item_span: Span,
        entry_span: Span,
        message: String,
    ) {
        if span_contains(entry_span, item_span) {
            self.error(code, item_span, message);
        } else {
            let diag = Diagnostic::error(code, message, entry_span)
                .with_related(item_span, "inherited from shared `foreign` block metadata");
            self.diagnostics.push(diag);
        }
    }
}
