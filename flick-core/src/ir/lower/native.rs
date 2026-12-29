//! The `@native` clauses of a module checked for every environment, the
//! built-in ones: each clause lowered beside the Flick body, so that a build
//! selects among them as the environment it targets does. The module's own
//! IR lowers the clause the default environment selects.

use std::collections::BTreeMap;
use std::{iter, mem};

#[cfg(not(target_arch = "wasm32"))]
use flick_backend_support::ownership::reconcile_module_ownership;
use flick_ir::{Exports, Initialization, Item, ItemKind, Module};
#[cfg(not(target_arch = "wasm32"))]
use serde::{Deserialize, Serialize};

use super::Lower;
use crate::diagnostics::Diagnostic;
use crate::resolve;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::when;
use crate::types::{
    NativeOverrideEnv, NativeOverrideInfo, OverrideSelection, Range, Typing, let_parts,
};

/// The lowered clauses of one top-level `let` with `@native` overrides.
#[derive(Debug, Clone, PartialEq)]
#[cfg_attr(not(target_arch = "wasm32"), derive(Serialize, Deserialize))]
pub struct NativeAlternative {
    /// The `when` condition of each clause, in source order.
    pub conditions: Vec<String>,
    /// The items of each clause.
    pub clauses: Vec<Vec<Item>>,
    /// The items of the Flick body.
    pub fallback: Vec<Item>,
    /// The clause the module's IR lowers; `None` when it lowers the body.
    pub lowered: Option<usize>,
}

/// The name a top-level item defines, as a clause or a body replaces it.
fn defined(item: &Item) -> Option<&str> {
    match &item.kind {
        ItemKind::Value { name, .. } => Some(name),
        ItemKind::Foreign(foreign) => Some(&foreign.name),
        ItemKind::Constructor(constructor) => Some(&constructor.name),
        _ => None,
    }
}

impl NativeAlternative {
    /// Calls `f` on the span of everything in the clauses and the body.
    pub fn each_span_mut(&mut self, f: &mut dyn FnMut(&mut flick_ir::Span)) {
        for items in self.clauses.iter_mut().chain([&mut self.fallback]) {
            // the IR walks the spans of a module's items
            let mut module = Module {
                builtin: false,
                name: String::new(),
                items: mem::take(items),
                types: Vec::new(),
                preambles: Vec::new(),
                labels: BTreeMap::new(),
                initialization: Initialization::default(),
                records: BTreeMap::new(),
                package: None,
                exports: Exports::default(),
            };
            module.each_span_mut(f);
            *items = module.items;
        }
    }

    /// Whether a clause stands for the definition of `name` on some target.
    #[cfg(all(feature = "contracts", feature = "native-project"))]
    pub(crate) fn replaces(&self, name: &str) -> bool {
        self.fallback.iter().any(|item| defined(item) == Some(name))
    }

    /// The clause `env` selects; `None` for the Flick body, also when the
    /// clauses are ambiguous there or `--no-native-overrides` is given.
    fn selected(&self, env: &NativeOverrideEnv) -> Option<usize> {
        if env.disable_native_overrides {
            return None;
        }
        let conditions: Option<Vec<when::Expr>> = (self.conditions.iter())
            .map(|c| when::parse(c).ok())
            .collect();
        match env.select(&conditions?) {
            OverrideSelection::Selected(i) => Some(i),
            OverrideSelection::None | OverrideSelection::Ambiguous(..) => None,
        }
    }
}

/// Whether `env` changes any `@native` clause selection from what was already
/// lowered into the module's default IR.
pub fn needs_native_selection(alternatives: &[NativeAlternative], env: &NativeOverrideEnv) -> bool {
    alternatives
        .iter()
        .any(|alternative| alternative.selected(env) != alternative.lowered)
}

/// `module`, lowered with the default environment's clauses, as `env`
/// selects among the clauses of `alternatives`: each `let` whose selection
/// differs gets the items of the clause or of the body in place of those it
/// had.
pub fn select_native(
    module: &mut Module,
    alternatives: &[NativeAlternative],
    env: &NativeOverrideEnv,
) {
    let mut changed_names: Vec<String> = Vec::new();
    for alternative in alternatives {
        let selected = alternative.selected(env);
        if selected == alternative.lowered {
            continue;
        }
        let items = |clause: Option<usize>| {
            clause.map_or(&alternative.fallback, |i| &alternative.clauses[i])
        };
        let names: Vec<&str> = items(alternative.lowered)
            .iter()
            .filter_map(defined)
            .collect();
        let replaced = |item: &Item| defined(item).is_some_and(|n| names.contains(&n));
        // a native type lowers no items: its constructors go first, before
        // any value that builds one
        let at = if names.is_empty() {
            0
        } else if let Some(at) = module.items.iter().position(replaced) {
            at
        } else {
            continue;
        };
        for name in &names {
            changed_names.push((*name).to_owned());
        }
        for name in items(selected).iter().filter_map(defined) {
            changed_names.push(name.to_owned());
        }
        module.items.retain(|item| !replaced(item));
        module.items.splice(at..at, items(selected).iter().cloned());
    }
    if !changed_names.is_empty() {
        for exported in &mut module.exports.values {
            if changed_names.iter().any(|n| n == &exported.name) {
                exported.ownership = None;
            }
        }
        module
            .exports
            .ownership_evidence
            .retain(|ev| !changed_names.iter().any(|n| n == &ev.item));
        #[cfg(not(target_arch = "wasm32"))]
        reconcile_module_ownership(module);
    }
}

/// The alternatives of each top-level `let` of `module` with `@native`
/// clauses, which its check recorded each of.
pub fn native_alternatives(
    module: &resolve::Module,
    typing: &Typing,
) -> Result<Vec<NativeAlternative>, Vec<Diagnostic>> {
    let mut decls = Vec::new();
    for decl in module.tree.nodes() {
        match decl.kind {
            K::LetDecl => decls.push(decl),
            K::RecGroup => decls.extend(
                (decl.nodes())
                    .filter(|n| n.kind == K::Members)
                    .flat_map(Node::nodes)
                    .filter(|n| n.kind == K::LetDecl),
            ),
            _ => {}
        }
    }
    let mut alternatives = represented_alternatives(module, typing);
    for (decl, typing) in decls.into_iter().flat_map(|decl| {
        iter::once(typing)
            .chain(typing.automatic.as_deref())
            .map(move |facts| (decl, facts))
    }) {
        // each with its condition, by index, in the order the check recorded them
        let clauses: Vec<_> = (typing.native_overrides.iter())
            .filter(|(range, _)| *range == decl.range())
            .map(|(_, info)| info.clone())
            .collect();
        if clauses.is_empty() {
            continue;
        }
        let Some(written) = let_parts(decl, module.text).name else {
            continue;
        };
        let name = typing.implementation_name(decl, &written);
        // each lowering is fresh, so it is the one the module's own IR has
        let lowered = |native: Option<&NativeOverrideInfo>| {
            let mut lower = Lower::new(module, typing);
            let span = lower.span(decl);
            let mut items = Vec::new();
            if let Some(info) = native {
                lower.fresh_definition();
                lower.native_items(decl, name, span, info.clone(), &mut items);
            } else {
                lower.no_native = true;
                lower.let_item(decl, span, &mut items);
            }
            if lower.diagnostics.is_empty() {
                Ok(items)
            } else {
                Err(lower.diagnostics)
            }
        };
        let conditions = (clauses.iter())
            .map(|info| condition(decl, info.override_range, module.text))
            .collect();
        alternatives.push(NativeAlternative {
            conditions,
            clauses: clauses
                .iter()
                .map(|info| lowered(Some(info)))
                .collect::<Result<_, _>>()?,
            fallback: lowered(None)?,
            lowered: clauses.iter().position(|info| info.enabled),
        });
    }
    Ok(alternatives)
}

/// The alternatives of each `type` with `@native when <cond>`: no items where
/// the condition holds, its constructors elsewhere.
fn represented_alternatives(module: &resolve::Module, typing: &Typing) -> Vec<NativeAlternative> {
    let mut alternatives = Vec::new();
    for decl in module.tree.nodes().filter(|n| n.kind == K::TypeDecl) {
        let Some(name) = decl.child_tokens().find(|t| t.kind == K::Con) else {
            continue;
        };
        let Some(represented) = typing.represented.get(name.text(module.text)) else {
            continue;
        };
        let mut lower = Lower::new(module, typing);
        lower.no_native = true;
        let span = lower.span(decl);
        let mut constructors = Vec::new();
        lower.type_items(decl, span, &mut constructors);
        alternatives.push(NativeAlternative {
            conditions: vec![represented.condition.clone()],
            clauses: vec![Vec::new()],
            fallback: constructors,
            lowered: represented.native.then_some(0),
        });
    }
    alternatives
}

/// The `when` condition of the clause at `range` of `decl`.
fn condition(decl: &Node, range: Range, text: &str) -> String {
    (decl.nodes())
        .find(|n| n.kind == K::NativeOverride && n.range() == range)
        .and_then(|ov| ov.nodes().find(|n| n.kind == K::WhenCond))
        .map_or_default(|cond| {
            let (start, end) = cond.range();
            text[start as usize..end as usize].trim().to_owned()
        })
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use flick_ir::ItemKind;

    use crate::project::builtins::builtin_bundle_of;
    use crate::types::NativeOverrideEnv;

    /// The kind of a definition in the builtin module selected by `env`.
    fn kind_in(env: &NativeOverrideEnv, module_name: &str, symbol: &str) -> &'static str {
        let bundle = builtin_bundle_of(false);
        let at = (bundle.modules.iter())
            .position(|m| m.name == module_name)
            .expect("builtin module");
        let module = bundle.module_for(at, Some(env));
        let item = (module.items.iter())
            .find(|item| match &item.kind {
                ItemKind::Value { name, .. } => name == symbol,
                ItemKind::Foreign(f) => f.name == symbol,
                _ => false,
            })
            .expect("builtin implementation");
        match item.kind {
            ItemKind::Foreign(_) => "foreign",
            _ => "body",
        }
    }

    #[test]
    fn a_build_selects_the_clauses_of_a_built_in_module_again() {
        let map_in = |env: &NativeOverrideEnv| kind_in(env, "List", "map_pure");
        let js = NativeOverrideEnv::official_js();
        assert_eq!(map_in(&js), "foreign", "`when js || go` binds it on js");
        let go = NativeOverrideEnv {
            active_tags: Some(BTreeSet::from(["go".to_owned(), "native".to_owned()])),
            active_backend_id: Some("flick/go".to_owned()),
            ..NativeOverrideEnv::official_js()
        };
        assert_eq!(map_in(&go), "foreign", "and on go");
        let other = NativeOverrideEnv {
            active_tags: Some(BTreeSet::from(["ext".to_owned()])),
            active_backend_id: Some("example/ext".to_owned()),
            ..NativeOverrideEnv::official_js()
        };
        assert_eq!(
            map_in(&other),
            "body",
            "another backend runs the Flick body"
        );
        let disabled = NativeOverrideEnv {
            disable_native_overrides: true,
            ..NativeOverrideEnv::official_js()
        };
        assert_eq!(map_in(&disabled), "body", "as `--no-native-overrides` does");
        for symbol in ["filter_pure", "filter_map_pure"] {
            for env in [&js, &go] {
                assert_eq!(kind_in(env, "List.Core", symbol), "foreign");
            }
            for env in [&other, &disabled] {
                assert_eq!(kind_in(env, "List.Core", symbol), "body");
            }
        }
        assert_eq!(kind_in(&js, "List.Core", "filter"), "body");
    }

    #[test]
    fn proven_byte_access_distinguishes_the_native_backend_from_the_go_host() {
        for (backend, host, expected) in [
            ("js", "node", "body"),
            ("go", "native", "body"),
            ("vm", "native", "foreign"),
            ("wasm", "wasi", "foreign"),
            ("native", "linux-x86_64", "foreign"),
            ("native", "linux-aarch64", "foreign"),
            ("native", "wasm32", "foreign"),
        ] {
            let env = NativeOverrideEnv {
                active_tags: Some(BTreeSet::from([backend.to_owned(), host.to_owned()])),
                active_backend_id: Some(format!("flick/{backend}")),
                ..NativeOverrideEnv::official_js()
            };
            assert_eq!(
                kind_in(&env, "Bytes", "get"),
                expected,
                "{backend} with {host}"
            );
        }
    }

    #[test]
    fn select_native_reconciles_ownership_metadata_for_all_builtin_modules() {
        let bundle = builtin_bundle_of(false);
        let go = NativeOverrideEnv {
            active_tags: Some(BTreeSet::from(["go".to_owned(), "native".to_owned()])),
            active_backend_id: Some("flick/go".to_owned()),
            ..NativeOverrideEnv::official_js()
        };
        let disabled = NativeOverrideEnv {
            disable_native_overrides: true,
            ..NativeOverrideEnv::official_js()
        };
        for env in [NativeOverrideEnv::official_js(), go.clone(), disabled] {
            let modules: Vec<_> = (0..bundle.modules.len())
                .map(|i| bundle.module_for(i, Some(&env)))
                .collect();
            let program =
                flick_ir::Program::new("test", modules, Vec::new(), &|f| format!("f{}", f.index()));
            let files: BTreeSet<_> = (0..program.files.len())
                .map(|i| flick_ir::FileId::new(u32::try_from(i).expect("file id")))
                .collect();
            let problems = flick_ir::validate(&program, &|_| false, &files);
            let ownership_problems: Vec<_> = problems
                .into_iter()
                .filter(|p| p.contains("ownership"))
                .collect();
            assert!(
                ownership_problems.is_empty(),
                "unexpected ownership validation errors after select_native: {ownership_problems:?}"
            );
        }
        let ring_idx = bundle
            .modules
            .iter()
            .position(|m| m.name == "HashRing")
            .expect("HashRing");
        let go_ring = bundle.module_for(ring_idx, Some(&go));
        for name in ["make", "add", "add_many"] {
            let exported = go_ring
                .exports
                .values
                .iter()
                .find(|v| v.name == name)
                .expect("HashRing export");
            assert!(
                exported.ownership.is_none(),
                "Go @native foreign `HashRing.{name}` must not keep Flick-body ownership summary"
            );
        }
    }
}
