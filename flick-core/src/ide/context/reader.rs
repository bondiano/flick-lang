//! Reads one definition: the names in it that need something, the handlers
//! around them and the places the tables say nothing of.

use std::collections::{BTreeMap, BTreeSet};

use super::body::{Body, HandledBy, Handler, Hole, Site, service_of};
use super::carried::{applied, carried, errors_of, parameters};
use super::describe::operations;
use super::row::{bare, labels};
use super::{Definition, Effect, EffectKind, EffectRow, Name, NameKind};
use crate::ide::{Ide, tree};
use crate::locals;
use crate::project::Analyzed;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::handle::{
    arm_pattern, failed_pattern, operation_path, or_alternatives, unwrap_as_outer,
};
use crate::types::lang::{self, Lang};
use crate::types::{Question, Range, Ref, Type, is_pattern, right_application};

pub(super) struct Reader<'a> {
    ide: &'a Ide<'a>,
    m: &'a Analyzed,
    text: &'a str,
    definition: &'a Definition,
    patterns: Vec<Range>,
    /// Of the holes met.
    binders: Vec<Range>,
    body: Body,
}

impl<'a> Reader<'a> {
    pub fn read(ide: &'a Ide<'a>, m: &'a Analyzed, definition: &'a Definition) -> Body {
        let mut reader = Self {
            ide,
            m,
            text: ide.text(m.file),
            definition,
            patterns: Vec::new(),
            binders: Vec::new(),
            body: Body::default(),
        };
        if let Some(node) = tree::find(&m.tree, definition.range) {
            reader.walk(node);
        }
        reader.sites();
        reader.body
    }

    fn walk(&mut self, node: &'a Node) {
        if is_pattern(node.kind) {
            self.patterns.push(node.range());
            return;
        }
        match node.kind {
            K::NameExpr => self.local(node),
            K::FieldExpr => self.field(node),
            K::QuestionExpr => self.question(node),
            K::CatchExpr => self.arms(node, HandledBy::Catch),
            K::TryExpr => self.arms(node, HandledBy::Try),
            K::ProvideExpr => self.provide(node),
            K::ResultExpr => self.handler(node, HandledBy::Result, node, Vec::new(), true),
            K::ScopeExpr => {
                let scope = lang::label(Lang::Scope).map(|l| Effect::new(EffectKind::Service, l));
                let named = scope.into_iter().map(|e| (e, true)).collect();
                self.handler(node, HandledBy::Scope, node, named, false);
            }
            K::AppExpr | K::BinExpr => self.call(node),
            _ => {}
        }
        for child in node.nodes() {
            self.walk(child);
        }
    }

    fn handler(
        &mut self,
        node: &Node,
        by: HandledBy,
        body: &Node,
        named: Vec<(Effect, bool)>,
        every_error: bool,
    ) {
        let keyword = match by {
            HandledBy::Catch => Some(K::CatchKw),
            HandledBy::Try => Some(K::TryKw),
            HandledBy::Provide => Some(K::ProvideKw),
            HandledBy::Result => Some(K::ResultKw),
            HandledBy::Scope => Some(K::ScopeKw),
            HandledBy::Call => None,
        };
        let token = node.child_tokens().find(|t| Some(t.kind) == keyword);
        // the second provider of a list has no keyword of its own
        let at = token.map_or(node.range(), |t| (t.start, t.end));
        self.body.handlers.push(Handler {
            by,
            at,
            body: body.range(),
            named,
            every_error,
        });
    }

    /// The names the graph found in the definition, by the types they have
    /// here. In generated code they have none: the one they were declared
    /// with stands for it.
    fn sites(&mut self) {
        let within = |at: Range, around: Range| around.0 <= at.0 && at.1 <= around.1;
        for (at, name) in &self.definition.uses {
            let value = matches!(name.kind, NameKind::Value | NameKind::Operation);
            if !value
                || !within(*at, self.definition.range)
                || self.patterns.iter().any(|p| within(*at, *p))
                || (self.body.sites.last()).is_some_and(|s| s.at == *at)
            {
                continue;
            }
            let ty = self.m.typing.types.get(at);
            let row = ty.map(EffectRow::of).or_else(|| self.ide.row(name));
            let mut needs = row.map_or_else(Vec::new, |row| row.effects());
            if let Some(service) = service_of(name)
                && !needs.contains(&service)
            {
                needs.push(service);
            }
            if needs.is_empty() {
                continue;
            }
            let own = self.ide.row(name).unwrap_or(EffectRow::Unknown);
            let given = ty.map_or_else(BTreeSet::new, parameters);
            let relayed = (needs.iter())
                .filter(|e| given.contains(e) && !own.names(e))
                .cloned()
                .collect();
            self.body.sites.push(Site {
                at: *at,
                name: name.clone(),
                needs,
                relayed,
            });
        }
        self.body.sites.sort_by_key(|s| s.at);
    }

    /// A parameter or a part of a value: what it runs is decided elsewhere.
    fn local(&mut self, node: &Node) {
        let at = node.range();
        let typing = &self.m.typing;
        if !matches!(typing.names.get(&at), Some(Ref::Local)) {
            return;
        }
        let Some(row) = typing.types.get(&at).map(EffectRow::of).filter(decides) else {
            return;
        };
        let name = node.text(self.text);
        let binder = (typing.binders.get(&at).copied())
            .or_else(|| locals::binder(&self.m.tree, at.0, &name, self.text));
        if let Some(binder) = binder {
            // the body of a local function is part of this one
            let bound_here = (tree::path_to(&self.m.tree, binder.0).iter())
                .any(|n| n.kind == K::LetDecl && n.nodes().next().map(Node::range) == Some(binder));
            if bound_here || self.binders.contains(&binder) {
                return;
            }
            self.binders.push(binder);
        }
        self.hole(at, name, Some(row));
    }

    fn hole(&mut self, at: Range, name: String, row: Option<EffectRow>) {
        self.body.holes.push(Hole { at, name, row });
    }

    /// A function kept in a record.
    fn field(&mut self, node: &Node) {
        let Some(label) = node.child_tokens().filter(|t| t.kind == K::Ident).last() else {
            return;
        };
        let at = (label.start, label.end);
        let name = label.text(self.text);
        let record = self.m.typing.fields.get(&at);
        let row = record.and_then(|record| self.field_type(record, name));
        if let Some(row) = row.map(EffectRow::of).filter(decides) {
            self.hole(at, name.to_owned(), Some(row));
        }
    }

    fn field_type(&self, record: &'a Type, label: &str) -> Option<&'a Type> {
        let mut ty = bare(record);
        // as far as aliases of aliases are followed elsewhere
        for _ in 0..8 {
            ty = match ty.spine().0 {
                Type::Record(row) => return row.get(label),
                Type::Con { module, name } => bare(self.ide.alias_body(module, name)?),
                _ => return None,
            };
        }
        None
    }

    /// `r?` on a `Result` in a runtime function: a failure with its error.
    fn question(&mut self, node: &'a Node) {
        if self.m.typing.questions.get(&node.range()) != Some(&Question::Result) {
            return;
        }
        let token = node.child_tokens().find(|t| t.kind == K::Question);
        let at = token.map_or(node.range(), |t| (t.start, t.end));
        let operand = node.nodes().next().and_then(|n| self.value_type(n));
        let [error, _] = operand.map_or_else(Vec::new, |ty| ty.spine().1)[..] else {
            return self.hole(at, "?".to_owned(), None);
        };
        let from_result = lang::item(Lang::FromResult);
        self.body.sites.push(Site {
            at,
            name: Name::new(&from_result.module, &from_result.name, NameKind::Value),
            needs: errors_of(error),
            relayed: Vec::new(),
        });
    }

    /// The type of an expression whose parts the checker noted.
    fn value_type(&self, node: &'a Node) -> Option<&'a Type> {
        match node.kind {
            K::NameExpr => self.m.typing.types.get(&node.range()).map(bare),
            K::ParenExpr => self.value_type(node.nodes().next()?),
            _ => {
                let (head, given) = call(node)?;
                let (_, rest) = applied(self.value_type(head)?, given);
                Some(rest)
            }
        }
    }

    fn call(&mut self, node: &'a Node) {
        let Some((head, given)) = call(node) else {
            return;
        };
        let Some(ty) = self.value_type(head).filter(|_| head.kind == K::NameExpr) else {
            return;
        };
        let (taken, rest) = applied(ty, given);
        let mut kept = carried(rest);
        kept.extend(EffectRow::of(ty).effects());
        let named: Vec<(Effect, bool)> = (taken.into_iter())
            .flat_map(carried)
            .filter(|e| !kept.contains(e))
            .map(|e| (e, true))
            .collect();
        if !named.is_empty() {
            self.body.handlers.push(Handler {
                by: HandledBy::Call,
                at: head.range(),
                body: node.range(),
                named,
                every_error: false,
            });
        }
    }

    fn provide(&mut self, node: &'a Node) {
        let mut parts = node.nodes();
        let (Some(layer), Some(body)) = (parts.next(), parts.next()) else {
            return;
        };
        let head = layer.nodes().next().map(Node::range);
        let tag = head.and_then(|at| self.m.typing.names.get(&at));
        let mut services = Vec::new();
        if self.m.typing.provided_ops.contains_key(&node.range())
            && let Some(Ref::ServiceTag(service)) = tag
        {
            services.push(service.clone());
        } else {
            match (self.value_type(layer)).map_or_else(Vec::new, |ty| ty.spine().1)[..] {
                [_, _, built] => labels(built, &mut services, &mut Vec::new()),
                _ => self.hole(layer.range(), "provide".to_owned(), None),
            }
        }
        let named = (services.iter())
            .map(|s| (Effect::new(EffectKind::Service, s), true))
            .collect();
        self.handler(node, HandledBy::Provide, body, named, false);
    }

    /// `catch` and `try … with`.
    fn arms(&mut self, node: &'a Node, by: HandledBy) {
        let Some(body) = node.nodes().next() else {
            return;
        };
        let mut named: BTreeMap<Effect, bool> = BTreeMap::new();
        let mut covered: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
        let mut every_error = false;
        for arm in node.nodes().filter(|n| n.kind == K::MatchArm) {
            let Some(pattern) = arm_pattern(arm).filter(|_| !arm.has_token(K::ReturnKw)) else {
                continue;
            };
            let guarded = arm.nodes().any(|n| n.kind == K::Guard);
            if operation_path(pattern, self.text).is_some() {
                let covers = self.m.typing.handled.get(&pattern.range());
                if let Some(name) = self.named_in(pattern, NameKind::Operation)
                    && let Some(service) = service_of(name)
                {
                    named.entry(service).or_insert(false);
                    if covers.is_some_and(|(_, _, covers)| *covers)
                        && let Some((service, operation)) = name.name.rsplit_once('.')
                    {
                        covered.entry(service).or_default().insert(operation);
                    }
                    self.complete(name, &covered, &mut named);
                }
                continue;
            }
            let outer = failed_pattern(pattern, self.text).unwrap_or(pattern);
            for one in or_alternatives(unwrap_as_outer(outer).0) {
                let one = failed_pattern(one, self.text).unwrap_or(one);
                if irrefutable(one) {
                    every_error |= !guarded;
                } else if let Some(name) = self.named_in(one, NameKind::Type) {
                    let whole = !guarded && one.nodes().all(irrefutable);
                    let error = format!("{}.{}", name.module, name.name);
                    *named
                        .entry(Effect::new(EffectKind::Error, &error))
                        .or_default() |= whole;
                }
            }
        }
        self.handler(node, by, body, named.into_iter().collect(), every_error);
    }

    /// Marks the service of `operation` when each of its operations has an
    /// arm that takes every call of it.
    fn complete(
        &self,
        operation: &Name,
        covered: &BTreeMap<&str, BTreeSet<&str>>,
        named: &mut BTreeMap<Effect, bool>,
    ) {
        let Some((service, _)) = operation.name.rsplit_once('.') else {
            return;
        };
        let export = (self.ide).export(&Name::new(&operation.module, service, NameKind::Type));
        let all = export.is_some_and(|export| {
            (operations(export).iter())
                .all(|o| (covered.get(service)).is_some_and(|c| c.contains(o.name.as_str())))
        });
        if let Some(effect) = service_of(operation).filter(|_| all) {
            named.insert(effect, true);
        }
    }

    /// The first name of `kind` in `pattern`: the outermost.
    fn named_in(&self, pattern: &Node, kind: NameKind) -> Option<&'a Name> {
        let (start, end) = pattern.range();
        (self.definition.uses.iter())
            .find(|(at, name)| name.kind == kind && start <= at.0 && at.1 <= end)
            .map(|(_, name)| name)
    }
}

/// Whether a value with this row runs something its user cannot see.
fn decides(row: &EffectRow) -> bool {
    match row {
        EffectRow::Known {
            services,
            errors,
            open,
        } => !(services.is_empty() && errors.is_empty() && open.is_empty()),
        EffectRow::Pure | EffectRow::Unknown => false,
    }
}

/// The function a call applies and how many arguments it gets.
fn call(node: &Node) -> Option<(&Node, usize)> {
    let (mut head, mut given) = match node.kind {
        K::AppExpr => (node.nodes().next()?, node.nodes().count() - 1),
        K::BinExpr if node.has_token(K::PipeGt) => (node.nodes().nth(1)?, 1),
        K::BinExpr if node.has_token(K::LtPipe) => {
            let parts = right_application(node.nodes().next()?, node.nodes().nth(1)?);
            (*parts.first()?, parts.len() - 1)
        }
        _ => return None,
    };
    while matches!(head.kind, K::ParenExpr | K::AppExpr) {
        if head.kind == K::AppExpr {
            given += head.nodes().count() - 1;
        }
        head = head.nodes().next()?;
    }
    Some((head, given))
}

/// Whether `pattern` matches whatever it is given, as far as its shape says.
fn irrefutable(pattern: &Node) -> bool {
    match pattern.kind {
        K::VarPat | K::WildcardPat => true,
        K::ParenPat | K::TuplePat | K::AsPat => pattern.nodes().all(irrefutable),
        _ => false,
    }
}
