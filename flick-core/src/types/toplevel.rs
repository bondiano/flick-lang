//! Declarations are order-independent. Infer recursive function groups
//! before checking bodies, then check uses of values for evaluation cycles.

use std::collections::{HashMap, HashSet};
use std::mem;

use super::Checker;
use super::bindings::{let_parts, pattern_names, signature_name};
use super::convert::is_type;
use super::inline_hints::FunctionAttribute;
use super::ownership::Lends;
use super::ty::Type;
use crate::diagnostics::codes;
use crate::iface::Namespace;
use crate::resolve::specializations;
use crate::source::Span;
use crate::syntax::cst::{Node, foreign_words};
use crate::syntax::kind::SyntaxKind as K;

mod automatic;
mod current;
mod cycles;
mod lookup;
mod rec_trial;
mod unsigned_rec;
use current::prev_non_attr;
pub(in crate::types) use current::{foreign_name, next_non_attr};

#[derive(Default)]
pub struct TopLevel<'a> {
    pub(super) max_params_by_function: &'a [(String, u32)],
    exported_values: HashSet<String>,
    by_name: HashMap<String, usize>,
    items: Vec<Item<'a>>,
    /// The item being checked, whose uses of other items are recorded.
    current: Option<usize>,
    edges: Vec<(usize, usize, Span)>,
    /// The arguments each foreign function of the module borrows.
    pub(super) lends: Vec<Lends>,
}

struct Item<'a> {
    names: Vec<String>,
    decl: &'a Node,
    sig: Option<&'a Node>,
    foreign_group: Option<&'a Node>,
    /// The signature's type and whether it has an explicit full `forall`.
    scheme: Option<(Type, bool)>,
    group: Option<usize>,
    function: bool,
    /// Whether `let rec` on this non-function already reported `FLICK-T012`.
    rec_value_reported: bool,
    state: State,
    /// Set while its `rec` group is checked and its recursion is monomorphic.
    rec: Option<usize>,
}

impl TopLevel<'_> {
    pub(super) fn set_exported(&mut self, names: impl IntoIterator<Item = String>) {
        self.exported_values.clear();
        self.exported_values.extend(names);
    }

    pub(super) fn is_exported(&self, name: &str) -> bool {
        self.exported_values.contains(name)
    }

    pub(super) fn has_signature(&self, name: &str) -> bool {
        self.by_name
            .get(name)
            .is_some_and(|&index| self.items[index].sig.is_some())
    }
    /// The enclosing definition, including user code spliced into generated blocks.
    pub fn definition_at(&self, offset: u32, generated: u32) -> Option<&str> {
        let holds = |i: &&Item| {
            let (start, end) = i.decl.range();
            start <= offset && offset < end
        };
        let spliced = |i: &&Item| covers(i.decl, offset, generated);
        let item = (self.items.iter().find(holds)).or_else(|| self.items.iter().find(spliced))?;
        item.names.first().map(String::as_str)
    }

    /// Whether the module declares the value `name` at its top level.
    pub fn declares(&self, name: &str) -> bool {
        self.by_name.contains_key(name)
    }
}

/// Whether a node of the user's code under `node`, before `generated`,
/// holds `offset`; a generated node may range from the user's code to its own.
pub(super) fn covers(node: &Node, offset: u32, generated: u32) -> bool {
    node.nodes().any(|n| {
        let (start, end) = n.range();
        (start <= offset && offset < end && end <= generated) || covers(n, offset, generated)
    })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum State {
    Waiting,
    Checking,
    Done,
}

impl<'a> Checker<'a> {
    pub fn module(&mut self, tree: &'a Node) {
        self.root = Some(tree);
        self.typing.suspended = super::suspended::marks(tree, self.text);
        let decls: Vec<&'a Node> = tree
            .nodes()
            .filter(|n| !matches!(n.kind, K::ModuleHeader | K::ImportDecl))
            .collect();
        self.declare_sync_services(&decls);
        self.declare_types(&decls);
        self.declare_cells(&decls);
        self.declare_labels(&decls);
        self.check_backend_attributes(tree, &decls);
        self.declare_classes(&decls);
        if let Some(header) = tree.nodes().find(|n| n.kind == K::ModuleHeader) {
            self.imported_conflicts(self.span(header));
        }
        let declared = self.declare_instances(&decls);
        self.declare_schemas(&decls);
        self.declare_checks(&decls);
        self.declare_invariants(&decls);
        let variants = specializations::variants(tree, self.text);
        self.name_specializations(tree, &variants);
        self.collect(tree, &decls);
        self.collect_pure_impls(&decls);
        self.collect_explicit_impls(&variants);
        self.collect_automatic_impls();
        self.foreign_contracts();
        if self.mode == super::BuiltinCheckMode::InterfaceOnly {
            for item in &mut self.top.items {
                if item.scheme.is_some() {
                    item.state = State::Done;
                }
            }
            for i in 0..self.top.items.len() {
                self.check_item(i);
            }
            self.makers(&decls);
            self.servers(&decls);
            return;
        }
        let skip_native = self.mode == super::BuiltinCheckMode::LoweringDefaultJs;
        if skip_native {
            for i in 0..self.top.items.len() {
                let (decl, scheme) = (self.top.items[i].decl, self.top.items[i].scheme.clone());
                if decl.kind == K::LetDecl
                    && scheme.is_some()
                    && decl.nodes().any(|n| n.kind == K::NativeOverride)
                    && self.check_native_overrides(decl, scheme.as_ref().map(|(s, _)| s), false)
                {
                    self.top.items[i].state = State::Done;
                }
            }
        }
        for i in 0..self.top.items.len() {
            self.check_item(i);
        }
        for decl in decls.iter().filter(|d| d.kind == K::ForeignGroup) {
            self.check_foreign_group_header(decl);
        }
        self.check_foreign_and_native_items(skip_native);
        for decl in decls.iter().filter(|d| d.kind == K::TypeDecl) {
            self.check_type_native(decl);
        }
        self.check_represented_uses(&decls);
        self.record_watched_bindings(&decls);
        self.class_defaults(&decls);
        self.solve_rows();
        self.settle_row_steps();
        self.check_local_passes();
        self.solve_classes(true);
        self.settle_widened();
        self.settle_ownership();
        self.check_instances(&declared);
        // lowering reads neither: `ir::builtin_laws` checks them when a proof asks
        if !skip_native {
            self.check_proofs(&decls);
            self.check_laws(&decls);
        }
        self.check_contracts(&decls);
        self.solve_rows();
        self.settle_widened();
        self.makers(&decls);
        self.servers(&decls);
        self.tagged_references(&decls);
        self.labelled(&decls);
        self.check_host_exports(&decls);
        self.check_function_attribute(FunctionAttribute::Inline, &decls);
        self.check_function_attribute(FunctionAttribute::Optimize, &decls);
        self.check_function_attribute(FunctionAttribute::NoAlloc, &decls);
        self.recursion();
        self.unknown_types();
        self.func_ref_dictionaries();
    }

    fn check_foreign_and_native_items(&mut self, skip_native: bool) {
        for i in 0..self.top.items.len() {
            let (decl, foreign_group, scheme) = (
                self.top.items[i].decl,
                self.top.items[i].foreign_group,
                self.top.items[i].scheme.clone(),
            );
            if matches!(decl.kind, K::ForeignDecl | K::ForeignEntry) {
                if let Some((scheme, _)) = scheme {
                    self.foreign_info_in(decl, foreign_group, &scheme);
                    self.settle_operators();
                } else {
                    self.check_foreign_meta_words(decl);
                }
            } else if decl.kind == K::LetDecl
                && decl.nodes().any(|n| n.kind == K::NativeOverride)
                && !(skip_native && scheme.is_some())
            {
                self.check_native_overrides(decl, scheme.as_ref().map(|(s, _)| s), false);
            }
        }
    }

    /// Pair signatures with definitions and register top-level names.
    fn collect(&mut self, tree: &Node, decls: &[&'a Node]) {
        let groups =
            super::FunctionGroups::of(tree, self.text, self.file, self.generated, Some(&self.env));
        self.typing
            .recursive_lets
            .extend(groups.members.keys().copied());
        #[cfg(feature = "ide")]
        self.typing.redundant_rec.extend(groups.redundant);

        for (i, decl) in decls.iter().enumerate() {
            match decl.kind {
                K::LetDecl => {
                    let sig = self.paired_signature(decls, i);
                    let own = groups.members.get(&decl.range()).copied();
                    if sig.is_none()
                        && !self.typing.specializations.contains_key(&decl.range())
                        && decl.nodes().any(|n| n.kind == K::NativeOverride)
                    {
                        self.missing_native_signature(decl);
                    }
                    self.add_item(decl, sig, own, None);
                }
                K::ForeignDecl => {
                    let sig = self.paired_signature(decls, i);
                    let blocked = foreign_words(decl)
                        .0
                        .is_some_and(|t| t.text(self.text) == "blocked");
                    if sig.is_none()
                        && !blocked
                        && !self.typing.specializations.contains_key(&decl.range())
                    {
                        let name = foreign_name(decl, self.text).unwrap_or_default();
                        self.error(
                            codes::T004,
                            self.span(decl),
                            format!("foreign `{name}` needs a signature right above it"),
                        );
                    }
                    self.add_item(decl, sig, None, None);
                }
                K::ForeignGroup => self.collect_foreign_group(decl),
                K::Signature => {
                    let following = next_non_attr(decls, i);
                    let next = following.filter(|d| self.pairs(decl, d));
                    // a block below that gave no code is reported already
                    let block = following.is_some_and(|d| d.kind == K::PluginDecl);
                    if next.is_none() && !block {
                        self.orphan_signature(decl, decls);
                    }
                }
                K::RecGroup => {
                    let members: Vec<&'a Node> = decl
                        .nodes()
                        .filter(|n| n.kind == K::Members)
                        .flat_map(Node::nodes)
                        .collect();
                    for (j, member) in members.iter().enumerate() {
                        match member.kind {
                            K::LetDecl => {
                                let sig = prev_non_attr(&members, j)
                                    .filter(|s| s.kind == K::Signature && self.pairs(s, member));
                                if sig.is_none()
                                    && member.nodes().any(|n| n.kind == K::NativeOverride)
                                {
                                    self.missing_native_signature(member);
                                }
                                self.add_item(
                                    member,
                                    sig,
                                    groups.members.get(&member.range()).copied(),
                                    None,
                                );
                            }
                            K::Signature
                                if !next_non_attr(&members, j)
                                    .is_some_and(|d| self.pairs(member, d)) =>
                            {
                                self.orphan_signature(member, &members);
                            }
                            _ => {}
                        }
                    }
                }
                _ => {}
            }
        }
    }

    pub(super) fn pairs(&self, sig: &Node, decl: &Node) -> bool {
        let name = signature_name(sig, self.text);
        name.is_some()
            && match decl.kind {
                K::LetDecl => let_parts(decl, self.text).name.as_deref() == name,
                K::ForeignDecl => foreign_name(decl, self.text) == name,
                _ => false,
            }
    }

    fn add_item(
        &mut self,
        decl: &'a Node,
        sig: Option<&'a Node>,
        group: Option<usize>,
        foreign_group: Option<&'a Node>,
    ) {
        let (mut names, function, rec_value_reported) =
            if matches!(decl.kind, K::ForeignDecl | K::ForeignEntry) {
                (
                    foreign_name(decl, self.text)
                        .map(str::to_owned)
                        .into_iter()
                        .collect(),
                    true,
                    false,
                )
            } else {
                let parts = let_parts(decl, self.text);
                let mut names = Vec::new();
                match (&parts.name, parts.pattern) {
                    (Some(name), _) => names.push(name.clone()),
                    (None, Some(pattern)) => pattern_names(pattern, self.text, &mut names),
                    _ => {}
                }
                let function = parts.is_function();
                let rec_value_reported = parts.rec && !function && parts.name.is_some();
                (names, function, rec_value_reported)
            };
        let scheme = sig
            .and_then(|s| s.nodes().find(|n| is_type(n.kind)))
            .map(|t| {
                let (scheme, explicit) = self.signature(t);
                self.redundant_owner_constraints(decl, foreign_group, t, &scheme);
                (
                    self.with_owner_constraints(decl, foreign_group, scheme),
                    explicit,
                )
            });
        let index = self.top.items.len();
        let implementation = self.typing.specializations.get(&decl.range());
        if let (Some(name), Some(helper)) = (names.first_mut(), implementation) {
            name.clone_from(helper);
        }
        for name in &names {
            if implementation.is_none() {
                self.env.declare(Namespace::Value, name);
            }
            self.top.by_name.insert(name.clone(), index);
            if let Some((scheme, _)) = &scheme {
                let entity = self.env.entity(Namespace::Value, name);
                self.env.set_value(entity, scheme.clone());
            }
        }
        self.top.items.push(Item {
            names,
            decl,
            sig,
            foreign_group,
            scheme,
            group,
            function,
            rec_value_reported,
            state: State::Waiting,
            rec: None,
        });
    }

    /// Checks an item, with its whole `rec` group, in a fresh context.
    pub(super) fn check_item(&mut self, i: usize) {
        if self.top.items[i].state != State::Waiting {
            return;
        }
        let members: Vec<usize> = match self.top.items[i].group {
            Some(g) => (0..self.top.items.len())
                .filter(|&j| {
                    self.top.items[j].group == Some(g) && self.top.items[j].state == State::Waiting
                })
                .collect(),
            None => vec![i],
        };
        // what the branches of a `match` around the name that asked for the
        // item learned is nothing of the item's either
        let outer = mem::take(&mut self.cx);
        let saved = (
            mem::replace(&mut self.store.level, 0),
            mem::take(&mut self.store.equalities),
            mem::take(&mut self.store.row_equalities),
            self.top.current,
            mem::take(&mut self.classes.wanted),
            mem::take(&mut self.classes.givens),
            mem::take(&mut self.classes.steps),
        );
        let unsigned_rec = self.top.items[members[0]].group.is_some()
            && members.iter().any(|&j| {
                self.top.items[j].decl.kind == K::LetDecl && self.top.items[j].scheme.is_none()
            });
        if unsigned_rec {
            for &j in &members {
                self.top.items[j].state = State::Checking;
            }
            self.check_unsigned_rec_group(&members);
        } else {
            for &j in &members {
                self.top.items[j].state = State::Checking;
                let monomorphic = matches!(self.top.items[j].scheme, Some((_, false)));
                if self.top.items[j].group.is_some() && monomorphic {
                    let name = self.top.items[j].names.first().cloned().unwrap_or_default();
                    self.top.items[j].rec = Some(self.new_rec(&name));
                }
            }
            for &j in &members {
                self.top.current = Some(j);
                self.check_definition(j);
                self.resolve_adaptive_reads_since(0);
                self.settle_operators();
            }
        }
        self.resolve_adaptive_reads_since(0);
        self.settle_rows(false);
        self.solve_classes(false);
        self.solve_rows();
        self.settle_row_steps();
        self.solve_classes(true);
        self.settle_widened();
        self.settle_ownership();
        let recs: Vec<usize> = members
            .iter()
            .filter_map(|&j| self.top.items[j].rec.take())
            .collect();
        self.finish_recs(&recs);
        for &j in &members {
            self.top.items[j].state = State::Done;
        }
        self.leave_cx(outer);
        (
            self.store.level,
            self.store.equalities,
            self.store.row_equalities,
            self.top.current,
            self.classes.wanted,
            self.classes.givens,
            self.classes.steps,
        ) = saved;
    }

    fn check_definition(&mut self, i: usize) {
        let item = &self.top.items[i];
        let (decl, scheme, rec) = (item.decl, item.scheme.clone(), item.rec);
        if decl.kind != K::LetDecl {
            return;
        }
        let parts = let_parts(decl, self.text);
        let Some(name) = parts.name.clone() else {
            let mark = self.cx.locals.len();
            self.pattern_let(decl, &parts, None);
            let bound: Vec<_> = self.cx.locals.drain(mark..).collect();
            for local in bound {
                let entity = self.env.entity(Namespace::Value, &local.name);
                let ty = self.zonk(&local.ty);
                self.env.set_value(entity, ty);
            }
            return;
        };
        let name = self
            .typing
            .specializations
            .get(&decl.range())
            .cloned()
            .unwrap_or(name);
        let entity = self.env.entity(Namespace::Value, &name);
        if let Some((scheme, _)) = scheme {
            let outer = self.begin_row_steps(&scheme);
            let runtime = self.check_signed(decl, &parts, &scheme, rec, None);
            self.end_row_steps(&name, outer);
            self.polymorphic_signature(&name, &scheme, runtime, decl, &parts);
            if let Some(binder) = parts.pattern {
                self.note_type(self.span(binder), &scheme);
            }
        } else {
            let ty = self.unsigned(decl, &parts, &name);
            if let Some(binder) = parts.pattern {
                self.note_type(self.span(binder), &ty);
            }
            self.env.set_value(entity, ty);
        }
    }
}
