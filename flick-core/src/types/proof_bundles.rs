//! A bundle, `proof name where lawful C T = { … }`: a lemma for each law of
//! `C` and of each of its superclasses, about the dictionary `C T` resolves
//! to. The record mirrors the dictionary: a superclass is a field holding
//! the record of its own laws.

use super::Checker;
use super::classes::{split, super_slot};
use super::convert::Free;
use super::kinds::Kind;
use super::module_contract::dictionary_type;
use super::proof_decls::GoalType;
use super::sugar_lints::unparen;
use super::ty::Type;
use super::typing::Ref;
use crate::logic;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;

/// The classes a bundle covers: a class with its arguments as types of
/// the domain, and the bundle of each superclass by its dictionary field.
/// `head` is the constraint, and `subject` the top-level value a bundle of
/// a named dictionary is about, as its module and name.
#[derive(Debug, Clone)]
pub struct Bundle {
    pub module: String,
    pub class: String,
    pub args: Vec<logic::Ty>,
    pub supers: Vec<(String, Bundle)>,
    pub head: Type,
    pub subject: Option<(String, String)>,
}

/// The constraint of a `lawful` goal and the value it names, or why it is
/// outside the domain.
pub(super) type Lawful = Result<(Type, Option<(String, String)>), String>;

impl Checker<'_> {
    /// The constraint of a `lawful` goal, wanted where the goal is so that
    /// its dictionary is the bundle's subject, with its record's lemmas
    /// typed; or why it is outside the domain.
    pub(super) fn lawful_goal(&mut self, goal: &Node, body: Option<&Node>) -> Lawful {
        let mut parts = goal.nodes();
        let constraint = match parts.next() {
            Some(head) => self.ty(head, &Kind::Constraint, Free::Reject),
            None => Type::Error,
        };
        if let Some(record) = body.and_then(record) {
            self.lemma_fields(record);
        }
        if let Some(from) = parts.next() {
            if let Some(dictionary) = dictionary_type(&constraint) {
                self.check(from, &dictionary);
            }
            // a bundle of a named dictionary is about the definition of a
            // top-level value; one supplied at run time has none to read
            let named = unparen(from);
            return match self.typing.names.get(&named.range()) {
                Some(Ref::Value { module, name }) if named.kind == K::NameExpr => {
                    Ok((constraint, Some((module.clone(), name.clone()))))
                }
                _ => Err(format!(
                    "`{}` is no top-level value: name the dictionary, since a bundle reads \
                     the definition of the value it is about",
                    from.text(self.text).trim()
                )),
            };
        }
        if constraint != Type::Error {
            self.want(constraint.clone(), self.span(goal));
        }
        Ok((constraint, None))
    }

    /// What a `lawful` goal states, once its types are settled.
    pub(super) fn bundle_goal(&mut self, lawful: Lawful, data: &mut logic::Data) -> GoalType {
        match lawful {
            Ok((constraint, subject)) => {
                let constraint = self.zonk(&constraint);
                match self.bundle(&constraint, data) {
                    Ok(bundle) => GoalType::Lawful(Bundle { subject, ..bundle }),
                    Err(Some(why)) => GoalType::Outside(why),
                    Err(None) => GoalType::Malformed,
                }
            }
            Err(why) => GoalType::Outside(why),
        }
    }

    fn bundle(
        &mut self,
        constraint: &Type,
        data: &mut logic::Data,
    ) -> Result<Bundle, Option<String>> {
        let ((module, class), args) = split(constraint).ok_or(None)?;
        let (module, class) = (module.to_owned(), class.to_owned());
        let args: Vec<Type> = args.into_iter().cloned().collect();
        let info = self.class_info(&module, &class).ok_or(None)?;
        let subst: Vec<(String, Type)> = (info.params.iter().cloned())
            .zip(args.iter().cloned())
            .collect();
        let mut supers = Vec::new();
        for (i, s) in info.supers.iter().enumerate() {
            if matches!(s, Type::Forall { .. }) {
                return Err(Some(format!(
                    "`{class}` has quantified superclass `{}` which proof bundles do not support",
                    self.show(s)
                )));
            }
            supers.push((
                super_slot(&info.supers, i),
                self.bundle(&s.substitute(&subst), data)?,
            ));
        }
        // a transparent alias is the type it stands for, as a lemma states it
        let args = (args.iter())
            .map(|a| {
                let a = self.unaliased(a);
                self.logic_type(&a, data)
            })
            .collect();
        Ok(Bundle {
            module,
            class,
            args,
            supers,
            head: constraint.clone(),
            subject: None,
        })
    }

    /// Types the value of each field of a bundle's record: a lemma, or the
    /// record of a superclass.
    fn lemma_fields(&mut self, record: &Node) {
        for field in record.nodes().filter(|n| n.kind == K::RecordField) {
            let Some(value) = field.nodes().last() else {
                continue;
            };
            match self::record(value) {
                Some(inner) => self.lemma_fields(inner),
                None => {
                    self.infer(value);
                }
            }
        }
    }
}

/// The named dictionary of a `lawful C T from d` goal, `d` without its
/// parentheses.
pub fn named_subject(goal: &Node) -> Option<&Node> {
    goal.nodes().nth(1).map(unparen)
}

/// The record `node` is, through the blocks that hold it.
pub fn record(node: &Node) -> Option<&Node> {
    match node.kind {
        K::RecordExpr => Some(node),
        K::Block | K::ParenExpr => node.nodes().next().and_then(record),
        _ => None,
    }
}
