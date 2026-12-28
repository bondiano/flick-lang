//! Lowering of a checked module to the typed IR. The checker has already
//! accepted the module, so every name has a recorded meaning; locals are
//! renamed apart within each top-level definition, and from the module's own
//! top-level values, so a name never needs shadowing in the generated code.

mod abstraction;
mod all_fields;
mod applicative_do;
mod comprehension;
#[cfg(feature = "contracts")]
pub mod contracts;
#[cfg(not(feature = "contracts"))]
#[path = "contracts_absent.rs"]
pub mod contracts;
mod conversions;
mod data_lift;
mod data_lift_types;
mod debug;
mod default_shape;
mod defer;
mod derived;
#[cfg(not(target_arch = "wasm32"))]
mod derived_types;
mod dict_coercions;
mod do_notation;
mod enums;
mod expr;
mod fields;
mod foreign;
mod generic;
mod handle;
mod holes;
mod index;
mod interpolation;
mod lambda;
mod lazy;
mod literals;
#[cfg(not(target_arch = "wasm32"))]
mod local_schemes;
mod loops;
pub(crate) mod native;
mod numeric;
mod owner_descriptors;
mod owners;
mod pattern;
pub mod proofs;
mod question;
mod ranges;
mod sections;
mod storage_primitive;
mod type_items;
mod types;
mod via;
mod wire;

use std::collections::{BTreeMap, HashMap, HashSet};
use std::mem;

#[cfg(not(target_arch = "wasm32"))]
use super::TypeRef;
use super::{Expr, ExprKind, Item, ItemKind, Lit, Module};
use crate::diagnostics::Diagnostic;
#[cfg(not(target_arch = "wasm32"))]
use crate::iface::LocalScheme;
use crate::iface::Namespace;
use crate::resolve;
use crate::source::{FileId, Span};
use crate::syntax::cst::{Node, foreign_group_entries};
use crate::syntax::kind::SyntaxKind as K;
use crate::types::{Dict, Range, StageKey, Typing, class_defaults, default_method, let_parts};

/// Lowers `module`, which checked without errors, with what its check recorded.
pub fn lower(module: &resolve::Module, typing: &Typing) -> Result<Module, Vec<Diagnostic>> {
    lower_inner(module, typing).map(|(ir, _)| ir)
}

/// [`lower`], alongside the module's lowered local `let` / `let rec` schemes
/// keyed by enclosing top-level item and unique local name (for `flick-model`).
#[cfg(not(target_arch = "wasm32"))]
pub fn lower_with_local_schemes(
    module: &resolve::Module,
    typing: &Typing,
) -> Result<(Module, Vec<LocalScheme>), Vec<Diagnostic>> {
    lower_inner(module, typing).map(|(ir, lower)| (ir, lower.local_schemes))
}

#[allow(clippy::too_many_lines)]
fn lower_inner<'a>(
    module: &'a resolve::Module,
    typing: &'a Typing,
) -> Result<(Module, Lower<'a>), Vec<Diagnostic>> {
    let pending = typing.pending_foreign_diagnostics();
    if !pending.is_empty() {
        return Err(pending);
    }
    let mut lower = Lower::new(module, typing);
    let mut items = Vec::new();
    for decl in module.tree.nodes() {
        lower.item(decl, &mut items);
        if let Some(pure) = typing.automatic.as_deref()
            && pure.specializations.contains_key(&decl.range())
        {
            lower.typing = pure;
            lower.item(decl, &mut items);
            lower.typing = typing;
        }
    }
    let root = all_fields::root_span(module);
    for (name, labels) in &typing.all_fields_instances {
        items.push(all_fields::instance(module.name, name, labels, root));
    }
    default_shape::extend_items(module.name, &typing.default_instances, root, &mut items);
    for info in &typing.instances {
        let span = Span::new(module.file, info.span.0, info.span.1);
        let methods = match (&info.derived, &info.generic, &info.enumerates) {
            (Some((dicts, constructors)), _, _) => {
                let constructors = constructors.as_deref();
                #[cfg_attr(target_arch = "wasm32", expect(unused_mut))]
                let mut methods = derived::methods(&info.class.1, dicts, constructors, span);
                #[cfg(not(target_arch = "wasm32"))]
                if let Some(decl) = lower.deriving_decl(module.tree, info.span) {
                    for (name, method) in &mut methods {
                        derived_types::fill(module.name, decl, name, method);
                    }
                }
                methods
            }
            (None, Some(generic), _) => generic::methods(generic, span),
            (None, None, Some(ty)) => enums::methods(&info.module, ty, span),
            (None, None, None) => {
                if let Some(via_info) = typing.via_instances.get(&info.name) {
                    via::methods(via_info, span)
                } else {
                    module
                        .tree
                        .nodes()
                        .find(|n| n.kind == K::InstanceDecl && n.range() == info.span)
                        .map_or_default(|decl| lower.methods(decl, &info.name))
                }
            }
        };
        items.push(Item {
            kind: ItemKind::Instance {
                info: Box::new(info.clone()),
                methods,
            },
            span,
        });
        if let Some(name) = typing.from_companions.get(&info.name) {
            items.push(conversions::into_companion(info, name, span));
        }
    }
    lower.extend_dict_coercions(&typing.dict_coercions, root, &mut items);
    if lower.diagnostics.is_empty() {
        let records = mem::take(&mut lower.records);
        let preambles = mem::take(&mut lower.preambles);
        #[cfg(not(target_arch = "wasm32"))]
        let mut exports = super::exports::host_exports(typing, &items);
        #[cfg(target_arch = "wasm32")]
        let exports = super::exports::host_exports(typing, &items);
        #[cfg(not(target_arch = "wasm32"))]
        {
            exports.ownership_evidence = mem::take(&mut lower.borrow_evidence);
        }
        Ok((
            Module {
                builtin: false,
                name: module.name.to_owned(),
                items,
                preambles,
                types: lower.ir_type_decls(),
                labels: typing.labelled.clone(),
                initialization: flick_ir::Initialization::default(),
                records,
                package: None,
                exports,
            },
            lower,
        ))
    } else {
        Err(lower.diagnostics)
    }
}

impl<'a> Lower<'a> {
    fn new(module: &'a resolve::Module, typing: &'a Typing) -> Self {
        Lower {
            module: module.name,
            text: module.text,
            file: module.file,
            generated: module.generated,
            typing,
            scope: Vec::new(),
            used: HashMap::new(),
            values: (typing.declarations.exports.iter())
                .filter(|e| e.entity.namespace == Namespace::Value)
                .map(|e| e.entity.name.as_str())
                .collect(),
            vars: HashSet::new(),
            loops: Vec::new(),
            result_exit: None,
            consumed: HashSet::new(),
            reuse: None,
            owners: HashMap::new(),
            entry_owners: HashMap::new(),
            hole_params: HashMap::new(),
            records: BTreeMap::new(),
            no_native: false,
            preambles: Vec::new(),
            #[cfg(not(target_arch = "wasm32"))]
            collecting_binders: None,
            #[cfg(not(target_arch = "wasm32"))]
            current_item: String::new(),
            #[cfg(not(target_arch = "wasm32"))]
            local_schemes: Vec::new(),
            #[cfg(not(target_arch = "wasm32"))]
            borrow_evidence: Vec::new(),
            diagnostics: Vec::new(),
        }
    }
}

/// A local in scope: its source name, whether a plugin generated it, and
/// its unique name.
type Bound = (String, bool, String);

struct Lower<'a> {
    module: &'a str,
    text: &'a str,
    file: FileId,
    /// Where generated code starts in `text`.
    generated: u32,
    typing: &'a Typing,
    /// Locals in scope.
    scope: Vec<Bound>,
    /// How often each source name was bound in the current definition.
    used: HashMap<String, u32>,
    /// The module's own values, as bound once: a backend may write one and
    /// a local under one plain name.
    values: HashSet<&'a str>,
    /// The unique names of the `let mut` variables of the current
    /// definition: a read of one is `ExprKind::Var`.
    vars: HashSet<String>,
    /// Enclosing control loops: `(optional_label, loop_id)`.
    loops: Vec<(Option<String>, String)>,
    /// Lazily allocated lexical target of a `Result` early return.
    result_exit: Option<String>,
    /// Ranges whose lift or dictionaries are applied already: a block and
    /// its only expression share one.
    consumed: HashSet<(Range, bool)>,
    /// While a later alternative of an or-pattern is lowered: the names
    /// the first one bound.
    reuse: Option<Vec<Bound>>,
    /// The owner local of each source `scope` used by a call or value plan.
    owners: HashMap<Range, String>,
    entry_owners: HashMap<StageKey, String>,
    /// Active expression-hole parameters keyed by `K::HoleExpr` range.
    hole_params: HashMap<Range, String>,
    /// The constructors over a record written in their declaration, with
    /// its labels (`Module::records`).
    records: BTreeMap<String, Vec<String>>,
    /// Whether a `let` lowers its Flick body even with an enabled `@native`
    /// clause: the body of a built-in one's alternatives.
    no_native: bool,
    /// Inline foreign module preambles (`foreign module inline "..."`).
    preambles: Vec<flick_ir::InlineCode>,
    /// Active pattern binder-type collector for [`Self::pattern_typed`].
    #[cfg(not(target_arch = "wasm32"))]
    collecting_binders: Option<Vec<(String, TypeRef)>>,
    /// Key of the top-level definition currently being lowered.
    #[cfg(not(target_arch = "wasm32"))]
    current_item: String,
    /// Lowered local `let` / `let rec` schemes for `declarations`.
    #[cfg(not(target_arch = "wasm32"))]
    local_schemes: Vec<LocalScheme>,
    /// Checked bounded borrow evidence (`borrow_owned` vs `borrow_read`) gathered during lowering.
    #[cfg(not(target_arch = "wasm32"))]
    borrow_evidence: Vec<flick_ir::OwnershipEvidence>,
    diagnostics: Vec<Diagnostic>,
}

impl Lower<'_> {
    fn span(&self, node: &Node) -> Span {
        let (start, end) = node.range();
        Span::new(self.file, start, end)
    }

    fn token_text(&self, node: &Node, kind: K) -> Option<String> {
        node.child_tokens()
            .find(|t| t.kind == kind)
            .map(|t| t.text(self.text).to_owned())
    }

    /// Binds a source name, written at `at`, to a fresh unique name.
    fn bind(&mut self, name: &str, at: u32) -> String {
        let count = (self.used.entry(name.to_owned()))
            .or_insert_with(|| u32::from(self.values.contains(name)));
        let unique = if *count == 0 {
            name.to_owned()
        } else {
            format!("{name}${count}")
        };
        *count += 1;
        let generated = at >= self.generated;
        self.scope
            .push((name.to_owned(), generated, unique.clone()));
        unique
    }

    /// A fresh unique name no source name refers to.
    fn hidden(&mut self, name: &str) -> String {
        let unique = self.bind(name, 0);
        self.scope.pop();
        unique
    }

    /// The unique name of the local `name` a name at `at` refers to: only
    /// generated names see generated locals.
    fn local(&self, name: &str, at: u32) -> Option<&str> {
        let generated = at >= self.generated;
        (self.scope.iter().rev())
            .find(|(n, g, _)| n == name && *g == generated)
            .map(|(_, _, u)| u.as_str())
    }

    fn dictionaries(&self, key: Range) -> Vec<Dict> {
        fn bind(lower: &Lower<'_>, key: Range, dict: &mut Dict) {
            match dict {
                Dict::Opened { binder, .. } => {
                    let unique = lower
                        .local(binder, key.0)
                        .unwrap_or_else(|| panic!("`{binder}` is an opened module in scope"));
                    *binder = unique.to_owned();
                }
                Dict::Instance { args, .. } => {
                    for arg in args {
                        bind(lower, key, arg);
                    }
                }
                Dict::Super { dict, .. } | Dict::Lambda { body: dict, .. } => {
                    bind(lower, key, dict);
                }
                Dict::Apply { func, args } => {
                    bind(lower, key, func);
                    for arg in args {
                        bind(lower, key, arg);
                    }
                }
                Dict::Structural { fields, .. } => {
                    for field in fields {
                        bind(lower, key, field);
                    }
                }
                _ => {}
            }
        }
        let mut dictionaries = self.typing.dicts.get(&key).cloned().unwrap_or_default();
        for dictionary in &mut dictionaries {
            bind(self, key, dictionary);
        }
        dictionaries
    }

    fn givens(&self, node: &Node) -> Vec<String> {
        self.typing
            .givens
            .get(&node.range())
            .cloned()
            .unwrap_or_default()
    }

    /// A definition starts with nothing in scope.
    fn fresh_definition(&mut self) {
        // The general and specialized definitions share source ranges.
        // Each applies its own lifts, coercions and dictionaries once,
        // and only the runtime body reads its entry's owner evidence.
        self.consumed.clear();
        self.owners.clear();
        self.entry_owners.clear();
        self.scope.clear();
        self.used.clear();
        self.vars.clear();
        self.hole_params.clear();
        #[cfg(not(target_arch = "wasm32"))]
        self.current_item.clear();
    }

    fn let_item(&mut self, decl: &Node, span: Span, items: &mut Vec<Item>) {
        self.fresh_definition();
        let mut parts = let_parts(decl, self.text);
        if let Some(helper) = self.typing.specializations.get(&decl.range()) {
            parts.name = Some(helper.clone());
        }
        let kind = match (&parts.name, parts.pattern) {
            (Some(name), _) => {
                if self.try_native_override(decl, name, span, items) {
                    return;
                }
                #[cfg(not(target_arch = "wasm32"))]
                self.current_item.clone_from(name);
                let (type_params, dict_constraints, ty) = self.ir_top_scheme(name);
                let dicts = self.givens(decl);
                let dict_constraints = if dict_constraints.len() == dicts.len() {
                    dict_constraints
                } else {
                    Vec::new()
                };
                let body = self.definition(decl);
                let ty = ty.or_else(|| body.ty.clone());
                ItemKind::Value {
                    name: name.clone(),
                    type_params,
                    dicts,
                    dict_constraints,
                    ty,
                    optimize: (self.typing.function_marks.optimize.iter())
                        .find_map(|(n, mode)| (n == name).then_some(*mode)),
                    // what `@no_alloc` checks has to stay a function of the program
                    inline: if self
                        .typing
                        .function_marks
                        .no_alloc
                        .iter()
                        .any(|d| d.item == *name)
                    {
                        Some(flick_ir::InlineHint::Never)
                    } else {
                        (self.typing.function_marks.inline.iter())
                            .find_map(|(n, hint)| (n == name).then_some(*hint))
                    },
                    body,
                }
            }
            (None, Some(pattern)) => {
                #[cfg(not(target_arch = "wasm32"))]
                {
                    self.current_item = format!("destructure {}..{}", span.start, span.end);
                }
                let body = self.definition(decl);
                let (pattern, binder_types) = self.top_pattern_typed(pattern);
                ItemKind::Destructure {
                    pattern,
                    binder_types,
                    body,
                }
            }
            (None, None) => return,
        };
        items.push(Item { kind, span });
    }

    fn item(&mut self, decl: &Node, items: &mut Vec<Item>) {
        let span = self.span(decl);
        match decl.kind {
            K::LetDecl => self.let_item(decl, span, items),
            K::RecGroup => {
                for member in decl
                    .nodes()
                    .filter(|n| n.kind == K::Members)
                    .flat_map(Node::nodes)
                {
                    self.item(member, items);
                }
            }
            K::ForeignPreamble => {
                if let Some(preamble) = self.foreign_preamble(decl) {
                    self.preambles.push(preamble);
                }
            }
            K::ForeignDecl => self.lower_foreign_decl(decl, None, span, items),
            K::ForeignGroup => {
                for entry in foreign_group_entries(decl) {
                    self.lower_foreign_decl(entry, Some(decl), self.span(entry), items);
                }
            }
            K::TypeDecl | K::ErrorDecl => self.type_items(decl, span, items),
            K::ClassDecl => {
                let Some(class) = self.token_text(decl, K::Con) else {
                    return;
                };
                for (method, member) in class_defaults(decl, self.text) {
                    self.fresh_definition();
                    let name = default_method(&class, &method);
                    #[cfg(not(target_arch = "wasm32"))]
                    self.current_item.clone_from(&name);
                    let body = self.definition(member);
                    let ty = body.ty.clone();
                    let kind = ItemKind::Value {
                        name,
                        type_params: Vec::new(),
                        dicts: self.givens(member),
                        dict_constraints: Vec::new(),
                        ty,
                        inline: None,
                        optimize: None,
                        body,
                    };
                    items.push(Item {
                        kind,
                        span: self.span(member),
                    });
                }
            }
            K::ServiceDecl => {
                if let Some(name) = self.token_text(decl, K::Con) {
                    let key = format!("{}.{name}", self.module);
                    items.push(Item {
                        kind: ItemKind::Service { name, key },
                        span,
                    });
                }
            }
            _ => {}
        }
    }

    /// The value a `let` defines: a function of its parameters, or its body.
    fn definition(&mut self, decl: &Node) -> Expr {
        let parts = let_parts(decl, self.text);
        let span = self.span(decl);
        let Some(body) = parts.body else {
            return Expr::new(ExprKind::Lit(Lit::Unit), span);
        };
        if parts.params.is_empty() {
            let expr = self.expr(body);
            return if self.typing.storage_at_once.contains(&decl.range()) {
                expr::at_once(expr)
            } else {
                expr
            };
        }
        let stages = self.typing.stages.get(&decl.range()).cloned();
        self.function(&parts.params, body, stages, span)
    }
}
