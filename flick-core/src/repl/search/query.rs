//! Query classification and `parse_type_at`-based type-query parsing for `:search`.
//!
//! Parses type signatures using [`crate::syntax::parse_type_at`], lowers the CST
//! into a closed [`Type`] with generalized free type variables, and detects
//! identifier/operator queries that should fall back to fuzzy name search.

use std::collections::{BTreeSet, HashSet};

use crate::diagnostics::{Diagnostic, Severity, codes};
use crate::source::{FileId, Span};
use crate::syntax::cst::{Node, Token};
use crate::syntax::kind::SyntaxKind as K;
use crate::syntax::lexer::lex;
use crate::syntax::parse_type_at;
use crate::types::{ArrowStage, Binder, Effects, Elided, Kind, ParamName, Scope, Type, lang::Lang};

use super::query_rows::RowDomain;

/// Result of classifying and parsing a raw `:search` query string.
#[derive(Debug, Clone)]
pub(super) enum ParsedQuery {
    /// A generalized type signature query.
    Type {
        /// Generalized type (`Type::Forall` when free variables are present).
        ty: Type,
        /// Wildcard variable names produced from `_` holes in the query.
        wildcards: BTreeSet<String>,
        /// True when the query was a single bare uppercase identifier (e.g. `List`)
        /// that may fall back to fuzzy name search if zero type hits exist.
        allow_name_fallback: bool,
    },
    /// A fuzzy name/operator search query.
    Name(String),
}

/// Classifies and parses `raw` into either a generalized type query or a name query.
pub(super) fn parse_search_query(
    raw: &str,
    file: FileId,
    known_types: &HashSet<String>,
) -> Result<ParsedQuery, Vec<Diagnostic>> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err(vec![Diagnostic::error(
            codes::S007,
            "expected a type signature or name after `:search`",
            Span::new(file, 0, 0),
        )]);
    }

    if is_operator_query(trimmed) || is_name_only_query(trimmed) {
        return Ok(ParsedQuery::Name(trimmed.to_owned()));
    }

    let is_single_upper = is_single_upper_con(trimmed);
    if is_single_upper && !known_types.contains(trimmed) {
        let short = trimmed.rsplit('.').next().unwrap_or(trimmed);
        if !known_types.contains(short) {
            return Ok(ParsedQuery::Name(trimmed.to_owned()));
        }
    }

    let (ty, wildcards) = parse_type_query(trimmed, file)?;
    Ok(ParsedQuery::Type {
        ty,
        wildcards,
        allow_name_fallback: is_single_upper,
    })
}

/// Parses `text` as a Flick type expression via [`parse_type_at`] and generalizes
/// every free type variable into an enclosing [`Type::Forall`].
pub(super) fn parse_type_query(
    text: &str,
    file: FileId,
) -> Result<(Type, BTreeSet<String>), Vec<Diagnostic>> {
    let (raw, mut diagnostics) = lex(text, file);
    if diagnostics.iter().any(|d| d.severity == Severity::Error) {
        return Err(diagnostics);
    }
    let tokens: Vec<Token> = raw
        .iter()
        .filter(|t| t.kind != K::Eof)
        .map(|t| Token {
            kind: t.kind,
            start: t.start,
            end: t.end,
        })
        .collect();
    let Some(fragment) = parse_type_at(text, file, &tokens, &[]) else {
        let len = u32::try_from(text.len()).unwrap_or(0);
        return Err(vec![Diagnostic::error(
            codes::S007,
            "expected a type expression",
            Span::new(file, 0, len),
        )]);
    };
    diagnostics.extend(fragment.diagnostics);
    if let Some(trailing) = tokens
        .iter()
        .find(|t| t.start >= fragment.end && !t.kind.is_trivia())
    {
        diagnostics.push(Diagnostic::error(
            codes::S007,
            format!("unexpected `{}` after type expression", trailing.text(text)),
            Span::new(file, trailing.start, trailing.end),
        ));
    }
    if diagnostics.iter().any(|d| d.severity == Severity::Error) {
        return Err(diagnostics);
    }

    let mut conv = QueryConverter::new(text);
    let body = conv.convert_type(&fragment.tree);
    let generalized = generalize_type(body, &conv.free_vars);
    Ok((generalized, conv.wildcards))
}

fn is_operator_query(s: &str) -> bool {
    let inner = s
        .strip_prefix('(')
        .and_then(|rest| rest.strip_suffix(')'))
        .map_or(s, str::trim);
    if inner.is_empty() || inner.contains(char::is_whitespace) {
        return false;
    }
    inner
        .chars()
        .all(|c| !c.is_alphanumeric() && c != '_' && !matches!(c, '(' | ')' | '{' | '}' | ','))
}

fn is_name_only_query(s: &str) -> bool {
    if s.contains(char::is_whitespace) {
        return false;
    }
    if s.chars().any(|c| {
        matches!(
            c,
            '(' | ')' | '{' | '}' | '[' | ']' | '^' | ',' | ';' | '|' | ':' | '~' | '>' | '='
        )
    }) {
        return false;
    }
    let last = s.rsplit('.').next().unwrap_or(s);
    let Some(first) = last.chars().next() else {
        return false;
    };
    (first.is_ascii_lowercase() || first == '_')
        && s.chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.' || c == '\'')
}

fn is_single_upper_con(s: &str) -> bool {
    if s.contains(char::is_whitespace) {
        return false;
    }
    let last = s.rsplit('.').next().unwrap_or(s);
    let Some(first) = last.chars().next() else {
        return false;
    };
    first.is_ascii_uppercase()
        && s.chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.')
}

pub(super) struct QueryConverter<'a> {
    pub(super) text: &'a str,
    bound: HashSet<String>,
    free_vars: Vec<(String, Kind)>,
    seen_free: HashSet<String>,
    wildcards: BTreeSet<String>,
    next_hole: u32,
}

impl<'a> QueryConverter<'a> {
    fn new(text: &'a str) -> Self {
        Self {
            text,
            bound: HashSet::new(),
            free_vars: Vec::new(),
            seen_free: HashSet::new(),
            wildcards: BTreeSet::new(),
            next_hole: 0,
        }
    }

    pub(super) fn record_var(&mut self, name: &str, kind: Kind) -> Type {
        if !self.bound.contains(name) && self.seen_free.insert(name.to_owned()) {
            self.free_vars.push((name.to_owned(), kind));
        }
        Type::Var(name.to_owned())
    }

    fn fresh_wildcard(&mut self) -> Type {
        let name = format!("_hole_{}", self.next_hole);
        self.next_hole += 1;
        self.wildcards.insert(name.clone());
        self.record_var(&name, Kind::Type)
    }

    pub(super) fn convert_type(&mut self, node: &Node) -> Type {
        let children: Vec<&Node> = node.nodes().collect();
        match node.kind {
            K::ParenType | K::SuspendedType | K::ErasedType | K::NamedParamType => children
                .first()
                .map_or(Type::Error, |inner| self.convert_type(inner)),
            K::UnitType => Type::lang(Lang::Unit),
            K::HoleType => self.fresh_wildcard(),
            K::NameType => self.convert_name(node, Kind::Type),
            K::AppType => {
                let Some((head, args)) = children.split_first() else {
                    return Type::Error;
                };
                let head_ty = self.convert_type(head);
                let arg_tys = args.iter().map(|arg| self.convert_type(arg));
                Type::apps(head_ty, arg_tys)
            }
            K::TupleType => Type::Tuple(children.iter().map(|c| self.convert_type(c)).collect()),
            K::ArrowType => self.convert_arrow(&children),
            K::ConstrainedType => self.convert_constrained(&children),
            K::ForallType => self.convert_forall(node, &children),
            K::ExistsType => self.convert_exists(node, &children),
            K::CaptureType => self.convert_capture(&children),
            K::RecordType => Type::Record(self.convert_record(&children)),
            K::RowType => self.convert_row_node(node, RowDomain::Service),
            K::UnionType => {
                let left = children
                    .first()
                    .map_or(Type::Error, |n| self.convert_type(n));
                let right = children
                    .get(1)
                    .map_or(Type::Error, |n| self.convert_type(n));
                Type::Union(Box::new(left), Box::new(right))
            }
            _ => Type::Error,
        }
    }

    pub(super) fn convert_name(&mut self, node: &Node, kind: Kind) -> Type {
        if node.has_token(K::NoneKw) {
            return Type::empty_row();
        }
        if let Some(tok) = node.child_tokens().find(|t| t.kind == K::String) {
            let raw = tok.text(self.text);
            let unquoted = raw
                .strip_prefix('"')
                .and_then(|s| s.strip_suffix('"'))
                .unwrap_or(raw);
            return Type::Symbol(unquoted.to_owned());
        }
        let text = node.text(self.text);
        let raw = text.trim();
        if raw.is_empty() {
            return Type::Error;
        }
        let last = raw.rsplit('.').next().unwrap_or(raw);
        if last.starts_with(|c: char| c.is_ascii_uppercase()) {
            let (module, name) = match raw.rsplit_once('.') {
                Some((m, n)) => (m, n),
                None => ("", raw),
            };
            Type::con(module, name)
        } else {
            self.record_var(raw, kind)
        }
    }

    fn convert_arrow(&mut self, children: &[&Node]) -> Type {
        let Some(param_node) = children.first() else {
            return Type::Error;
        };
        let param = self.convert_type(param_node);
        let (effects, result_node) = match children.get(1) {
            Some(eff) if eff.kind == K::EffectAnnot => (
                Some(Box::new(self.convert_effect_annot(eff))),
                children.get(2),
            ),
            other => (None, other),
        };
        let result = result_node.map_or(Type::Error, |n| self.convert_type(n));
        Type::Fun {
            param_name: ParamName::none(),
            param: Box::new(param),
            effects,
            stage: ArrowStage::Pure,
            result: Box::new(result),
        }
    }

    fn convert_effect_annot(&mut self, node: &Node) -> Effects {
        let mut rows = node.nodes().filter(|n| n.kind == K::Row);
        let services = rows.next().map_or_else(Type::empty_row, |r| {
            self.convert_row_node(r, RowDomain::Service)
        });
        let errors = rows.next().map_or_else(Type::empty_row, |r| {
            self.convert_row_node(r, RowDomain::Error)
        });
        Effects::new(services, errors)
    }

    fn convert_constrained(&mut self, children: &[&Node]) -> Type {
        let Some(lhs) = children.first() else {
            return Type::Error;
        };
        let mut constraints = Vec::new();
        self.collect_constraints(lhs, &mut constraints);
        let rhs = children
            .get(1)
            .map_or(Type::Error, |n| self.convert_type(n));
        match rhs {
            Type::Forall {
                vars,
                constraints: mut inner,
                body,
            } => {
                constraints.append(&mut inner);
                Type::Forall {
                    vars,
                    constraints,
                    body,
                }
            }
            body => Type::Forall {
                vars: Vec::new(),
                constraints,
                body: Box::new(body),
            },
        }
    }

    fn collect_constraints(&mut self, node: &Node, out: &mut Vec<Type>) {
        match node.kind {
            K::ParenType => {
                if let Some(inner) = node.nodes().next() {
                    self.collect_constraints(inner, out);
                }
            }
            K::TupleType => {
                for item in node.nodes() {
                    self.collect_constraints(item, out);
                }
            }
            _ => out.push(self.convert_type(node)),
        }
    }

    fn convert_forall(&mut self, node: &Node, children: &[&Node]) -> Type {
        let mut names: Vec<String> = node
            .child_tokens()
            .filter(|t| t.kind == K::Ident)
            .map(|t| t.text(self.text).to_owned())
            .collect();
        names.extend(
            node.nodes()
                .filter(|n| n.kind == K::TypeParam)
                .filter_map(|p| p.child_tokens().find(|t| t.kind == K::Ident))
                .map(|t| t.text(self.text).to_owned()),
        );
        let added: Vec<String> = names
            .iter()
            .filter(|n| self.bound.insert((*n).clone()))
            .cloned()
            .collect();
        let body = children
            .iter()
            .rfind(|n| n.kind != K::TypeParam)
            .map_or(Type::Error, |n| self.convert_type(n));
        for n in &added {
            self.bound.remove(n);
        }
        let binders: Vec<Binder> = names
            .into_iter()
            .map(|name| Binder::new(name, Kind::Type))
            .collect();
        match body {
            Type::Forall {
                mut vars,
                constraints,
                body,
            } => {
                vars.splice(0..0, binders);
                Type::Forall {
                    vars,
                    constraints,
                    body,
                }
            }
            other => Type::Forall {
                vars: binders,
                constraints: Vec::new(),
                body: Box::new(other),
            },
        }
    }

    fn convert_exists(&mut self, node: &Node, children: &[&Node]) -> Type {
        let binder = node
            .child_tokens()
            .find(|t| t.kind == K::Con)
            .map_or_else(String::new, |t| t.text(self.text).to_owned());
        let contract = children
            .first()
            .map_or(Type::Error, |n| self.convert_type(n));
        let body = children
            .get(1)
            .map_or(Type::Error, |n| self.convert_type(n));
        Type::Exists {
            scope: Scope::default(),
            binder,
            contract: Box::new(contract),
            body: Box::new(body),
        }
    }

    fn convert_capture(&mut self, children: &[&Node]) -> Type {
        let Some(base_node) = children.first() else {
            return Type::Error;
        };
        let base = self.convert_type(base_node);
        let Some(cap_node) = children.get(1) else {
            return base;
        };
        let captures = self.convert_capture_set(cap_node);
        if matches!(base, Type::Var(_)) {
            Type::Bounded {
                ty: Box::new(base),
                captures: Box::new(captures),
            }
        } else {
            Type::Captured {
                ty: Box::new(base),
                captures: Box::new(captures),
                value: false,
                elided: Elided::default(),
            }
        }
    }
}

fn generalize_type(body: Type, free_vars: &[(String, Kind)]) -> Type {
    if free_vars.is_empty() {
        return body;
    }
    let binders: Vec<Binder> = free_vars
        .iter()
        .map(|(name, kind)| Binder::new(name.clone(), kind.clone()))
        .collect();
    match body {
        Type::Forall {
            mut vars,
            constraints,
            body,
        } => {
            vars.splice(0..0, binders);
            Type::Forall {
                vars,
                constraints,
                body,
            }
        }
        other => Type::Forall {
            vars: binders,
            constraints: Vec::new(),
            body: Box::new(other),
        },
    }
}
