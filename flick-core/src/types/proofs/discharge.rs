//! Each obligation decided once the module is solved: the facts of its path
//! settled into atoms, the invariants of the projections they name added,
//! and the check of the type proved, refuted, or neither.

use std::mem;
use std::rc::Rc;

use super::bounds::emptiness;
use super::formula::{Atom, Fact, Raw, Value, word};
use super::interval::{Bound, Op};
use super::logic::{Formula, Knowledge};
use super::rel::RelDomain;
use super::{Checker, Pending};
use crate::diagnostics::codes;
use crate::iface::{Entity, Namespace};
use crate::numeric::Num;
use crate::syntax::cst::Node;
use crate::syntax::kind::SyntaxKind as K;
use crate::types::patterns::is_pattern;
use crate::types::sugar_lints::unparen;
use crate::types::ty::Stage;
use crate::types::typing::{Range, Ref};

/// Facts established on a path: propositional + single-variable interval
/// knowledge paired with the bounded relational `Int` solver (`#2761`).
pub(super) struct Established {
    knowledge: Knowledge<Atom>,
    rel: RelDomain,
}

impl Established {
    pub(super) fn holds(&self, formula: &Formula<Atom>) -> Option<bool> {
        match formula {
            Formula::Const(b) => Some(*b),
            Formula::Atom(atom) => self.decide_atom(atom),
            Formula::Not(x) => self.holds(x).map(|b| !b),
            Formula::And(x, y) | Formula::Or(x, y) => {
                let decides = matches!(formula, Formula::Or(..));
                if self.holds(x)? == decides {
                    Some(decides)
                } else {
                    self.holds(y)
                }
            }
            Formula::Opaque => None,
        }
    }

    fn decide_atom(&self, atom: &Atom) -> Option<bool> {
        if let Some(known) = self.knowledge.decide_atom(atom) {
            return Some(known);
        }
        match atom {
            Atom::Compare {
                value,
                op,
                bound: Bound::Int(k),
            } => self.rel.decide_compare(value, *op, *k),
            Atom::Order {
                left,
                op: Op::Lt,
                right,
            } => self.rel.decide_order(left, right),
            _ => None,
        }
    }

    pub(super) fn missing<'f>(
        &self,
        formula: &'f Formula<Atom>,
        wanted: bool,
    ) -> Option<&'f Formula<Atom>> {
        match formula {
            Formula::Const(b) => (*b != wanted).then_some(formula),
            Formula::Atom(_) => (self.holds(formula) != Some(wanted)).then_some(formula),
            Formula::Not(x) => self.missing(x, !wanted),
            Formula::And(x, y) | Formula::Or(x, y) => {
                let decides = matches!(formula, Formula::Or(..));
                if self.holds(x) == Some(!decides) {
                    self.missing(y, wanted)
                } else {
                    self.missing(x, wanted)
                }
            }
            Formula::Opaque => None,
        }
    }
}

impl Checker<'_> {
    /// Decides each obligation once the module is solved: its operators and
    /// its dictionaries are known.
    pub(in crate::types) fn discharge_proofs(&mut self) {
        if self.proofs.contracts.is_empty() && !self.proofs.indexes {
            return;
        }
        self.proofs.given = self.typing.dictionary_sites();
        self.validate_contracts();
        for (at, span, index) in mem::take(&mut self.proofs.uses) {
            // a contract that does not hold is reported, and gives nothing
            if self.proofs.applied.contains(&at) || !self.proofs.contracts[index].active {
                continue;
            }
            let shown = self.operation_name(index, at);
            let message = format!(
                "`{shown}` makes a value only applied to one: it is no function to name alone, pass or apply in part"
            );
            self.error(codes::T079, span, message);
        }
        let summaries: Vec<Option<Formula<Atom>>> = (0..self.proofs.contracts.len())
            .map(|i| self.check_summary(i))
            .collect();
        for pending in mem::take(&mut self.proofs.pending) {
            if self.proofs.contracts[pending.contract].active {
                self.decide_proof(&pending, &summaries);
            }
        }
        self.discharge_reads(&summaries);
    }

    fn operation_name(&self, index: usize, at: Range) -> String {
        let contract = &self.proofs.contracts[index];
        if self.proofs.spelled.contains(&at) {
            format!("{}.{}", contract.ty, contract.prove)
        } else {
            contract.constructor.clone()
        }
    }

    fn decide_proof(&mut self, pending: &Pending, summaries: &[Option<Formula<Atom>>]) {
        let contract = &self.proofs.contracts[pending.contract];
        let check = Formula::Atom(Atom::Call {
            module: contract.module.clone(),
            name: contract.check.clone(),
            argument: pending.subject.clone(),
        });
        let knowledge = self.established(&pending.facts, &[&pending.subject], summaries);
        let summary = (summaries[pending.contract].as_ref())
            .map(|s| s.map(&mut |a: &Atom| Formula::Atom(a.given(&pending.subject))));
        let results = [Some(&check), summary.as_ref()].map(|f| f.and_then(|f| knowledge.holds(f)));
        if results.contains(&Some(true)) {
            return;
        }
        let ty = contract.ty.clone();
        let argument = &self.text[pending.argument.start as usize..pending.argument.end as usize];
        let runtime = format!("`{ty}.parse {argument}` checks it when the program runs");
        let wanted = summary.as_ref().unwrap_or(&check);
        if results.contains(&Some(false)) {
            let part = (knowledge.missing(wanted, true)).map_or_else(String::new, |f| {
                format!(": `{}` is false here", self.proof_shown(f))
            });
            let message = format!("the check of `{ty}` fails for this value{part}; {runtime}");
            self.error(codes::T078, pending.span, message);
            return;
        }
        let part = match knowledge.missing(wanted, true) {
            Some(f) => format!("nothing here establishes `{}`", self.proof_shown(f)),
            None => "its check goes beyond what the compiler reads".to_owned(),
        };
        let message =
            format!("cannot prove the check of `{ty}` holds for this value: {part}; {runtime}");
        self.error(codes::T077, pending.span, message);
    }

    /// What the facts of a path establish, with what holds of any value
    /// they or `subjects` name.
    pub(super) fn established(
        &self,
        facts: &[Fact],
        subjects: &[&Value],
        summaries: &[Option<Formula<Atom>>],
    ) -> Established {
        let mut facts: Vec<(Rc<Formula<Atom>>, bool)> = (facts.iter())
            .map(|(f, b)| (Rc::new(self.settle_fact(f)), *b))
            .collect();
        // each `T.value v` the facts name holds the invariant of `T`
        let (mut projections, mut lengths) = (Vec::new(), Vec::new());
        for subject in subjects {
            known_in(subject, &mut projections, &mut lengths);
        }
        for (fact, _) in &facts {
            fact.each_atom(&mut |a| match a {
                Atom::Call { argument: v, .. }
                | Atom::Truth(v)
                | Atom::Compare { value: v, .. }
                | Atom::Equals { value: v, .. } => known_in(v, &mut projections, &mut lengths),
                Atom::Member {
                    key: left,
                    map: right,
                }
                | Atom::Order { left, right, .. } => {
                    known_in(left, &mut projections, &mut lengths);
                    known_in(right, &mut projections, &mut lengths);
                }
            });
        }
        for (index, of) in projections {
            let held = &self.proofs.contracts[index];
            let atom = Atom::Call {
                module: held.module.clone(),
                name: held.check.clone(),
                argument: Value::Projection(index, of),
            };
            facts.push((Rc::new(Formula::Atom(atom)), true));
        }
        let unfold = |atom: &Atom| {
            let Atom::Call {
                module,
                name,
                argument,
            } = atom
            else {
                return None;
            };
            if let Some(definition) =
                emptiness(module, name, &self.proofs.counted(argument.clone()))
            {
                return Some(definition);
            }
            let index = self.proofs.checked_by(module, name)?;
            let summary = summaries[index].as_ref()?;
            Some(summary.map(&mut |a| Formula::Atom(a.given(argument))))
        };
        // no collection has fewer than no elements
        for value in lengths {
            let atom = Atom::Compare {
                value,
                op: Op::Ge,
                bound: Bound::Int(0),
            };
            facts.push((Rc::new(Formula::Atom(atom)), true));
        }
        let knowledge = Knowledge::of(&facts, &unfold);
        let rel = self.build_rel_domain(&knowledge, subjects);
        Established { knowledge, rel }
    }

    /// The atoms of `fact` that stay atoms once the module is solved: a call
    /// that takes a dictionary depends on more than its argument, and a call
    /// whose arrow is not pure (`effects: None`) can observe or change state
    /// between evaluations.
    fn settle_fact(&self, fact: &Formula<Raw>) -> Formula<Atom> {
        fact.map(&mut |raw: &Raw| {
            if !self.atom_muts_are_int(&raw.atom) {
                return Formula::Opaque;
            }
            match &raw.atom {
                Atom::Call { module, name, .. }
                    if self.proofs.given.contains(&raw.at) || !self.is_pure_call(module, name) =>
                {
                    Formula::Opaque
                }
                // a comparison an `Ord` decides, or of a constant the type does not
                // hold, is none the logic reads
                Atom::Compare { value, op, bound } => {
                    let c = bound.value();
                    let bound = match self.proofs.compared.get(&raw.at) {
                        Some(Num::Int) if c.fract() == 0.0 => {
                            let within = (f64::from(i32::MIN)..=f64::from(i32::MAX)).contains(&c);
                            #[allow(
                                clippy::cast_possible_truncation,
                                reason = "an integer within i32"
                            )]
                            within.then_some(Bound::Int(c as i32))
                        }
                        Some(Num::Float) if c.is_finite() => Some(*bound),
                        _ => None,
                    };
                    bound.map_or(Formula::Opaque, |bound| {
                        Formula::Atom(Atom::Compare {
                            value: value.clone(),
                            op: *op,
                            bound,
                        })
                    })
                }
                // one atom for the four comparisons: `a >= b` is `not (a < b)`
                Atom::Order { left, op, right } => {
                    if self.proofs.compared.get(&raw.at) != Some(&Num::Int) {
                        return Formula::Opaque;
                    }
                    let less = |left: &Value, right: &Value| {
                        Formula::Atom(Atom::Order {
                            left: left.clone(),
                            op: Op::Lt,
                            right: right.clone(),
                        })
                    };
                    match op {
                        Op::Lt => less(left, right),
                        Op::Gt => less(right, left),
                        Op::Ge => Formula::Not(Box::new(less(left, right))),
                        Op::Le => Formula::Not(Box::new(less(right, left))),
                    }
                }
                atom => Formula::Atom(atom.clone()),
            }
        })
    }

    pub(super) fn value_muts_are_int(&self, value: &Value) -> bool {
        match value {
            Value::Mut(at, _) => self.is_mut_int(*at),
            Value::Projection(_, inner) | Value::Length(_, inner) => self.value_muts_are_int(inner),
            Value::Local(_) | Value::Once(_) | Value::Param | Value::Lit(_) => true,
        }
    }

    fn atom_muts_are_int(&self, atom: &Atom) -> bool {
        match atom {
            Atom::Call { argument: v, .. }
            | Atom::Truth(v)
            | Atom::Compare { value: v, .. }
            | Atom::Equals { value: v, .. } => self.value_muts_are_int(v),
            Atom::Member {
                key: left,
                map: right,
            }
            | Atom::Order { left, right, .. } => {
                self.value_muts_are_int(left) && self.value_muts_are_int(right)
            }
        }
    }

    /// Whether `module.name` is a top-level value whose first arrow is pure
    /// (`Stage::Pure`). Runtime (`->{…}`) and Sync arrows can read or mutate
    /// state such as `Ref` cells or services, so repeated calls with the same
    /// argument cannot be identified as one Boolean fact.
    fn is_pure_call(&self, module: &str, name: &str) -> bool {
        let entity = Entity {
            module: module.to_owned(),
            namespace: Namespace::Value,
            name: name.to_owned(),
        };
        let Some(scheme) = self.env.value(&entity) else {
            return false;
        };
        matches!(self.arrow_stages(scheme).first(), Some(Stage::Pure))
    }

    /// What the check of the invariant at `index` is, of its parameter: the
    /// body of a `fun`, or a call of the function it names.
    pub(super) fn check_summary(&self, index: usize) -> Option<Formula<Atom>> {
        let contract = &self.proofs.contracts[index];
        if let Some(summary) = &contract.summary {
            return Some(summary.clone());
        }
        let body = contract.body?;
        let mut statements = unparen(body).nodes();
        let node = match (statements.next(), statements.next()) {
            (Some(only), None) => unparen(only),
            _ => return None,
        };
        let mut size = 64;
        let raw = match node.kind {
            K::FunExpr => {
                let mut params = node.nodes().filter(|n| is_pattern(n.kind));
                let (Some(param), None) = (params.next(), params.next()) else {
                    return None;
                };
                let name = word(param, self.text)?;
                let lambda = node.nodes().find(|n| n.kind == K::Block)?;
                let parameter = |n: &Node| {
                    let n = unparen(n);
                    let local = self.typing.names.get(&n.range()) == Some(&Ref::Local);
                    (local && word(n, self.text) == Some(name)).then_some(Value::Param)
                };
                if param.kind != K::VarPat {
                    return None;
                }
                self.proof_formula(lambda, &mut size, &parameter)
            }
            K::NameExpr => match self.typing.names.get(&node.range()) {
                Some(Ref::Value { module, name }) => Formula::Atom(Raw {
                    atom: Atom::Call {
                        module: module.clone(),
                        name: name.clone(),
                        argument: Value::Param,
                    },
                    at: node.range(),
                }),
                _ => return None,
            },
            _ => return None,
        };
        Some(self.settle_fact(&raw))
    }
}

/// The projections `value` is or holds, innermost first, and the lengths.
fn known_in(value: &Value, out: &mut Vec<(usize, Rc<Value>)>, lengths: &mut Vec<Value>) {
    match value {
        Value::Projection(index, of) => {
            known_in(of, out, lengths);
            if !out.iter().any(|(i, v)| i == index && v == of) {
                out.push((*index, Rc::clone(of)));
            }
        }
        Value::Length(_, of) => {
            known_in(of, out, lengths);
            if !lengths.contains(value) {
                lengths.push(value.clone());
            }
        }
        _ => {}
    }
}
