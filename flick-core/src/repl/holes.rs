//! Typed holes (`_`) in REPL expression position: infers each hole's expected
//! type without evaluating the phrase and ranks in-scope fitting bindings
//! (locals first, then earlier REPL phrases, then open imports).

use std::cmp::Reverse;
use std::collections::{BTreeSet, HashSet};
use std::fmt::Write as _;
use std::path::Path;
use std::slice;

use super::Session;
use super::holes_scan::{
    HoleSite, apply_replacements, apply_replacements_tracked, extract_t024_type,
    find_expression_holes, is_let_only_decl_phrase, peel_probe_params,
};
use super::holes_unify::{
    FitTier, HoleFit, candidate_fit, clean_hole_type, is_excluded_prelude_fit,
};
use super::let_bang::is_internal_binding;
use super::render::{Layout, Name, Space};

use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::sort::sort_unstable_dyn;
use crate::source::FileId;
use crate::types::{Type, builtins, show_signature};

/// Maximum number of fitting in-scope names reported per typed hole.
const MAX_HOLE_FITS: usize = 8;
const HOLE_PROBE_FN: &str = "__repl_hole_probe";
const TYPE_PARSE_FN: &str = "__repl_hole_ty_parse";

struct InferredHole {
    ty: Option<Type>,
    fallback_text: Option<String>,
    local_types: Vec<(String, Type)>,
}

impl Session {
    /// Checks `input` for expression-position `_` holes. When at least one hole
    /// is present, returns `Some(diagnostics)` reporting `found hole : T` and
    /// ranked in-scope fits without mutating the session or evaluating anything.
    pub(super) fn check_expression_holes(
        &mut self,
        input: &str,
        file: FileId,
        expression: bool,
        module: &str,
        path: &Path,
    ) -> Option<Vec<Diagnostic>> {
        if !input.contains('_') {
            return None;
        }
        let sites = find_expression_holes(input, file, expression);
        if sites.is_empty() {
            return None;
        }

        let probed = if expression || is_let_only_decl_phrase(input, file) {
            self.infer_holes_via_probe(input, file, expression, module, path, &sites)
        } else {
            None
        };

        let inferred: Vec<InferredHole> = match probed {
            Some(results) => results,
            None => {
                self.infer_holes_via_todo_fallback(input, file, expression, module, path, &sites)
            }
        };

        self.files.remove(path);

        let mut diagnostics = Vec::with_capacity(sites.len());
        for (site, hole) in sites.iter().zip(inferred) {
            let shown = match (&hole.ty, hole.fallback_text) {
                (Some(ty), _) => show_signature(&clean_hole_type(ty)),
                (None, Some(text)) => text,
                (None, None) => "_".to_owned(),
            };
            let mut diag =
                Diagnostic::error(codes::T024, format!("found hole : {shown}"), site.span);
            if let Some(ty) = hole.ty.as_ref() {
                let fits = self.collect_hole_fits(ty, &hole.local_types);
                if fits.is_empty() {
                    diag = diag
                        .with_fix(|| (format!("no in-scope bindings match `{shown}`"), Vec::new()));
                } else {
                    let mut note = String::from("valid hole fits:");
                    for fit in &fits {
                        let clean = clean_hole_type(&fit.ty);
                        let _ = write!(note, "\n  {} : {}", fit.name, show_signature(&clean));
                    }
                    diag = diag.with_fix(|| (note, Vec::new()));
                }
            }
            diagnostics.push(diag);
        }

        Some(diagnostics)
    }

    /// Primary strategy: replaces each hole with a fresh parameter
    /// `__repl_h0 .. __repl_h{m-1}` of a probe function and reads each hole's
    /// exact inferred `Type` from the checker's exported scheme.
    fn infer_holes_via_probe(
        &mut self,
        input: &str,
        _file: FileId,
        expression: bool,
        module: &str,
        path: &Path,
        sites: &[HoleSite],
    ) -> Option<Vec<InferredHole>> {
        let hole_params: Vec<String> = (0..sites.len()).map(|i| format!("__repl_h{i}")).collect();
        let replacements: Vec<(u32, u32, String)> = sites
            .iter()
            .enumerate()
            .map(|(i, site)| (site.span.start, site.span.end, hole_params[i].clone()))
            .collect();
        let rewritten = apply_replacements(input, &replacements);
        let scheme = self.run_probe_module(module, path, &hole_params, &rewritten, expression)?;
        let hole_types = peel_probe_params(&scheme, sites.len())?;

        let mut results = Vec::with_capacity(sites.len());
        for (idx, (site, ty)) in sites.iter().zip(hole_types).enumerate() {
            let local_types = if site.locals.is_empty() {
                Vec::new()
            } else {
                self.infer_hole_locals(input, expression, module, path, sites, idx, &site.locals)
            };
            results.push(InferredHole {
                ty: Some(ty),
                fallback_text: None,
                local_types,
            });
        }
        Some(results)
    }

    #[expect(clippy::too_many_arguments, reason = "hole local capture probe inputs")]
    fn infer_hole_locals(
        &mut self,
        input: &str,
        expression: bool,
        module: &str,
        path: &Path,
        sites: &[HoleSite],
        hole_idx: usize,
        locals: &[String],
    ) -> Vec<(String, Type)> {
        if let Some(captured) =
            self.try_capture_locals(input, expression, module, path, sites, hole_idx, locals)
        {
            return captured;
        }
        // If one local cannot be captured (e.g. a mutable binding), try each
        // local individually so the remaining locals still get exact types.
        let mut out = Vec::new();
        for local in locals {
            if let Some(mut one) = self.try_capture_locals(
                input,
                expression,
                module,
                path,
                sites,
                hole_idx,
                slice::from_ref(local),
            ) {
                out.append(&mut one);
            }
        }
        out
    }

    #[expect(clippy::too_many_arguments, reason = "hole local capture probe inputs")]
    fn try_capture_locals(
        &mut self,
        input: &str,
        expression: bool,
        module: &str,
        path: &Path,
        sites: &[HoleSite],
        hole_idx: usize,
        locals: &[String],
    ) -> Option<Vec<(String, Type)>> {
        let mut params: Vec<String> = (0..sites.len()).map(|i| format!("__repl_h{i}")).collect();
        let cap_names: Vec<String> = (0..locals.len())
            .map(|j| format!("__repl_cap{j}"))
            .collect();
        params.extend(cap_names.iter().cloned());

        let cap_expr = if locals.len() == 1 {
            format!("({} {})", cap_names[0], locals[0])
        } else {
            let items: Vec<String> = cap_names
                .iter()
                .zip(locals.iter())
                .map(|(cap, loc)| format!("{cap} {loc}"))
                .collect();
            format!("({})", items.join(", "))
        };

        let replacements: Vec<(u32, u32, String)> = sites
            .iter()
            .enumerate()
            .map(|(i, site)| {
                let text = if i == hole_idx {
                    format!("((fun _ -> __repl_h{i}) {cap_expr})")
                } else {
                    format!("__repl_h{i}")
                };
                (site.span.start, site.span.end, text)
            })
            .collect();
        let rewritten = apply_replacements(input, &replacements);
        let scheme = self.run_probe_module(module, path, &params, &rewritten, expression)?;
        let peeled = peel_probe_params(&scheme, params.len())?;

        let mut out = Vec::with_capacity(locals.len());
        for (local, cap_ty) in locals.iter().zip(peeled.into_iter().skip(sites.len())) {
            let clean = clean_hole_type(&cap_ty);
            let inner = match clean {
                Type::Forall { body, .. } => *body,
                other => other,
            };
            if let Type::Fun { param, .. } = inner {
                out.push((local.clone(), *param));
            }
        }
        Some(out)
    }

    fn run_probe_module(
        &mut self,
        module: &str,
        path: &Path,
        params: &[String],
        body: &str,
        expression: bool,
    ) -> Option<Type> {
        let mut own: BTreeSet<Name> = BTreeSet::new();
        own.insert((Space::Value, HOLE_PROBE_FN.to_owned()));
        let head = self.command_head(module, &own);
        let previous_it = self
            .scope
            .names
            .get(&(Space::Value, "it".to_owned()))
            .map(|(_, m)| m.clone());
        let param_list = params.join(" ");

        let build_layout = |wrap_task: bool| {
            let mut layout = Layout::default();
            layout.generated(&head);
            layout.generated(&format!("let {HOLE_PROBE_FN} {param_list} =\n"));
            if let Some(prev) = previous_it.as_deref() {
                layout.generated(&format!("  let it = {prev}.it\n"));
            }
            let indent = if wrap_task {
                layout.generated("  task {\n");
                "    "
            } else {
                "  "
            };
            for line in body.lines() {
                layout.generated(indent);
                layout.generated(line);
                layout.generated("\n");
            }
            if !expression {
                layout.generated(indent);
                layout.generated("()\n");
            }
            if wrap_task {
                layout.generated("  }\n");
            }
            layout
        };

        let (_, mut diags, mut comp) = self.check_and_sign(path, build_layout(false));
        if self.has_pure_init_error(path, &diags) {
            (_, diags, comp) = self.check_and_sign(path, build_layout(true));
        }
        let has_err = diags.iter().any(|d| d.severity == Severity::Error);
        let scheme = Self::binding_scheme(&comp, module, HOLE_PROBE_FN);
        if has_err && scheme.is_none() {
            return None;
        }
        scheme
    }

    /// Fallback strategy for top-level signed declarations, instances, etc.:
    /// replaces each `_` with `(todo : _)`, reads the checker's `T024`
    /// inferred type text, and resolves it into a `Type`.
    fn infer_holes_via_todo_fallback(
        &mut self,
        input: &str,
        _file: FileId,
        expression: bool,
        module: &str,
        path: &Path,
        sites: &[HoleSite],
    ) -> Vec<InferredHole> {
        let mut replacements = Vec::with_capacity(sites.len());
        for site in sites {
            replacements.push((site.span.start, site.span.end, "(todo : _)".to_owned()));
        }
        let (rewritten, injected_ranges) = apply_replacements_tracked(input, &replacements);
        let head = self.command_head(module, &BTreeSet::new());
        let previous_it = self
            .scope
            .names
            .get(&(Space::Value, "it".to_owned()))
            .map(|(_, m)| m.clone());
        let layout = if expression {
            Layout::expression(&head, &rewritten, previous_it.as_deref())
        } else {
            Layout::declarations(&head, &rewritten)
        };
        let (layout, diags, _) = self.check_and_sign(path, layout);
        let mod_file = self.file_of(path);

        let mut shown_by_hole: Vec<Option<String>> = vec![None; sites.len()];
        if let Some(mod_file) = mod_file {
            for diag in &diags {
                if diag.code != codes::T024 {
                    continue;
                }
                let Some(span) = diag.span else {
                    continue;
                };
                if span.file != mod_file {
                    continue;
                }
                let Some(placed) = layout.place(span, mod_file) else {
                    continue;
                };
                let Some(ty_text) = extract_t024_type(&diag.message) else {
                    continue;
                };
                for (i, &(r_start, r_end)) in injected_ranges.iter().enumerate() {
                    if placed.start >= r_start && placed.end <= r_end {
                        shown_by_hole[i] = Some(ty_text.to_owned());
                    }
                }
            }
        }

        let mut results = Vec::with_capacity(sites.len());
        for shown in shown_by_hole {
            let parsed_ty = shown
                .as_deref()
                .and_then(|text| self.parse_type_in_session(module, path, text));
            results.push(InferredHole {
                ty: parsed_ty,
                fallback_text: shown,
                local_types: Vec::new(),
            });
        }
        results
    }

    fn parse_type_in_session(&mut self, module: &str, path: &Path, ty_text: &str) -> Option<Type> {
        let mut own: BTreeSet<Name> = BTreeSet::new();
        own.insert((Space::Value, TYPE_PARSE_FN.to_owned()));
        let head = self.command_head(module, &own);
        let src = format!("{TYPE_PARSE_FN} : ({ty_text}) -> Unit\nlet {TYPE_PARSE_FN} _ = ()\n");
        let layout = Layout::declarations(&head, &src);
        let (_, diags, comp) = self.check_and_sign(path, layout);
        if diags.iter().any(|d| d.severity == Severity::Error) {
            return None;
        }
        let scheme = Self::binding_scheme(&comp, module, TYPE_PARSE_FN)?;
        peel_probe_params(&scheme, 1)?.into_iter().next()
    }

    /// Collects and ranks up to [`MAX_HOLE_FITS`] in-scope bindings whose type
    /// unifies with `hole_ty` (locals -> session phrases -> open imports).
    fn collect_hole_fits(&self, hole_ty: &Type, local_types: &[(String, Type)]) -> Vec<HoleFit> {
        let mut seen: HashSet<String> = HashSet::new();
        let mut fits: Vec<HoleFit> = Vec::new();

        // Tier 0: lexical locals at the hole site (innermost first).
        let local_count = local_types.len();
        for (idx, (name, ty)) in local_types.iter().enumerate() {
            if !seen.insert(name.clone()) {
                continue;
            }
            if let Some(specificity) = candidate_fit(ty, hole_ty, FitTier::Local) {
                fits.push(HoleFit {
                    name: name.clone(),
                    ty: ty.clone(),
                    tier: FitTier::Local,
                    sub_tier: 0,
                    specificity,
                    recency: local_count.saturating_sub(idx),
                });
            }
        }

        // Tier 1 (earlier REPL phrases) and Tier 2 (explicit open imports).
        for ((space, name), (phrase_idx, source_mod)) in &self.scope.names {
            if is_internal_binding(name) || name.contains('$') || !seen.insert(name.clone()) {
                continue;
            }
            let Some(phrase) = self.phrases.get(*phrase_idx) else {
                continue;
            };
            let Some(export) = phrase.names.iter().find(|e| {
                e.entity.name == *name
                    && Space::of(e.entity.namespace) == *space
                    && e.scheme.is_some()
            }) else {
                continue;
            };
            let Some(scheme) = export.scheme.as_ref() else {
                continue;
            };
            let is_session = source_mod.starts_with("Repl.P");
            let tier = if is_session {
                FitTier::Session
            } else {
                FitTier::OpenImport
            };
            let sub_tier = u8::from(is_session && name == "it");
            if let Some(specificity) = candidate_fit(scheme, hole_ty, tier) {
                fits.push(HoleFit {
                    name: name.clone(),
                    ty: scheme.clone(),
                    tier,
                    sub_tier,
                    specificity,
                    recency: *phrase_idx + 1,
                });
            }
        }

        // Tier 2 (Prelude open imports).
        if let Some(prelude) = builtins().iter().find(|i| i.module == "Prelude") {
            for export in &prelude.exports {
                let name = &export.entity.name;
                if is_internal_binding(name) || seen.contains(name) {
                    continue;
                }
                let Some(scheme) = export.scheme.as_ref() else {
                    continue;
                };
                if is_excluded_prelude_fit(name, scheme) {
                    continue;
                }
                if let Some(specificity) = candidate_fit(scheme, hole_ty, FitTier::OpenImport) {
                    seen.insert(name.clone());
                    fits.push(HoleFit {
                        name: name.clone(),
                        ty: scheme.clone(),
                        tier: FitTier::OpenImport,
                        sub_tier: 1,
                        specificity,
                        recency: 0,
                    });
                }
            }
        }

        sort_unstable_dyn(&mut fits, &mut |a, b| {
            (
                a.tier,
                a.sub_tier,
                a.specificity,
                Reverse(a.recency),
                &a.name,
            )
                .cmp(&(
                    b.tier,
                    b.sub_tier,
                    b.specificity,
                    Reverse(b.recency),
                    &b.name,
                ))
        });
        fits.truncate(MAX_HOLE_FITS);
        fits
    }
}
