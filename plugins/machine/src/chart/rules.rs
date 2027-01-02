//! The rules of the states at one depth, and the search from the innermost
//! active state outwards.

use flick_plugin::{Arm, Expr, NodeId, Pat, Span, Ty};

use super::{ENTER, LEAVE, RAISED};
use crate::code::{Code, DATA, INPUT, PHASE, STATE};
use crate::part::Case;
use crate::read::{Next, Outcome, Rule};

pub const RULES: &str = "State$rules";
pub const SELECT: &str = "State$select";
const NEXT: &str = "State$next";
const MOVE: &str = "State$move";
const WHY: &str = "State$why";

/// The states whose work an input asks for, in the order of that work, for
/// each state that may be active: its path, then theirs.
type Ways = Vec<(Vec<usize>, Vec<usize>)>;

impl Code<'_> {
    /// `Machine.Move State Internal Command Reason`.
    pub fn move_type(&mut self) -> NodeId {
        let internal = if self.declared.internal.is_empty() {
            "Never"
        } else {
            "Internal"
        };
        self.applied("Machine.Move", &["State", internal, "Command", "Reason"])
    }

    /// What the rules for the states at `depth` make of an input.
    pub fn of_depth(&mut self, depth: usize) -> [NodeId; 2] {
        let machine = self.declared;
        let rules = self.rules_at(depth);
        let mut arms = Vec::new();
        for &(rule, place) in &rules {
            let phase = self.source(rule, place);
            let input = self.input(rule);
            let pattern = self.b.at(rule.whole).pat(Pat::Tuple(vec![phase, input]));
            let body = self.chosen(rule, place);
            arms.push(Arm {
                pattern,
                guard: None,
                body,
            });
        }
        self.b.at(self.block.whole());
        if depth == 1 {
            for case in &machine.terminal {
                let phase = self.any_of(case);
                let any = self.b.pat(Pat::Wildcard);
                let pattern = self.b.pat(Pat::Tuple(vec![phase, any]));
                let refused = self.refused("Machine.Terminal");
                let body = self.moved(refused, None);
                arms.push(Arm {
                    pattern,
                    guard: None,
                    body,
                });
            }
        }
        if !self.covers(depth, &rules) {
            let pattern = self.b.pat(Pat::Wildcard);
            let refused = self.refused("Machine.Unhandled");
            let body = self.call("Machine.Passed", vec![refused]);
            arms.push(Arm {
                pattern,
                guard: None,
                body,
            });
        }
        let pair = [PHASE, INPUT].map(|n| self.name(n)).into();
        let scrutinee = self.b.expr(Expr::Tuple(pair));
        let body = self.b.expr(Expr::Match { scrutinee, arms });
        let after_input = |(rule, _): &(&Rule, usize)| Span {
            start: rule.input.1.end,
            end: rule.whole.end,
        };
        let spans: Vec<_> = rules.iter().map(after_input).collect();
        let body = self.reading(&spans, body);
        self.b.at(self.block.whole());
        let (state, pattern) = (self.name(STATE), self.taken());
        let body = self.matched(state, pattern, body);
        self.over_input(&format!("{RULES}{depth}"), body)
    }

    /// Whether every pair of a state and an input has an arm before the last:
    /// an arm nothing reaches would be a warning in code the user did not
    /// write.
    fn covers(&self, depth: usize, rules: &[(&Rule, usize)]) -> bool {
        let machine = self.declared;
        let here = (0..machine.states.len()).filter(|i| machine.path(*i).len() == depth);
        let shallow = machine.leaves().any(|leaf| leaf.len() < depth);
        rules.len() == here.count() * self.inputs()
            && !shallow
            && (depth == 1 || machine.terminal.is_empty())
            && rules.iter().all(|(rule, _)| rule.is_total(self.block))
    }

    /// `name : State -> input -> Machine.Move …`, with `body` over both.
    fn over_input(&mut self, name: &str, body: NodeId) -> [NodeId; 2] {
        let moved = self.move_type();
        let input = self.input_type();
        self.over(name, input, moved, body)
    }

    /// The innermost rule that takes the input. One whose condition fails
    /// leaves it to the state around.
    pub fn select(&mut self, depths: &[usize]) -> [NodeId; 2] {
        self.b.at(self.block.whole());
        let mut body = None;
        for depth in depths {
            let arguments = [STATE, INPUT].map(|n| self.name(n)).into();
            let own = self.call(&format!("{RULES}{depth}"), arguments);
            let Some(outer) = body else {
                body = Some(own);
                continue;
            };
            // the refusal of the outer states, or of these when it says more
            let (inner_why, outer_why) = (format!("{WHY}{depth}"), WHY);
            let both = [inner_why.as_str(), outer_why].map(|n| self.name(n)).into();
            let refused = self.call("Machine.passed_on", both);
            let refused = self.call("Machine.Passed", vec![refused]);
            let outer = self.unless(outer, outer_why, refused);
            body = Some(self.unless(own, &inner_why, outer));
        }
        let body = body.unwrap_or_else(|| self.name(STATE));
        self.over_input(SELECT, body)
    }

    /// `match moved with | Machine.Passed why -> otherwise | move -> move`.
    fn unless(&mut self, scrutinee: NodeId, why: &str, otherwise: NodeId) -> NodeId {
        let why = self.var(why);
        let passed = self.b.pat(Pat::Con {
            name: "Machine.Passed".into(),
            arguments: vec![why],
        });
        let (other, same) = (self.var(MOVE), self.name(MOVE));
        let arms = [(passed, otherwise), (other, same)].map(|(pattern, body)| Arm {
            pattern,
            guard: None,
            body,
        });
        self.b.expr(Expr::Match {
            scrutinee,
            arms: arms.into(),
        })
    }

    /// `Machine.Moved decision raised`.
    pub fn moved(&mut self, decision: NodeId, raised: Option<NodeId>) -> NodeId {
        let raised = raised.unwrap_or_else(|| self.b.expr(Expr::Items(Vec::new())));
        self.call("Machine.Moved", vec![decision, raised])
    }

    /// The pattern of the state of a rule, with those around it.
    fn source(&mut self, rule: &Rule, place: usize) -> NodeId {
        let inner = if self.declared.is_group(place) {
            let any = self.b.at(rule.whole).pat(Pat::Wildcard);
            let name = self.text(rule.phase);
            self.b.pat(Pat::Con {
                name,
                arguments: vec![any],
            })
        } else {
            self.of_leaf(rule)
        };
        self.b.at(rule.whole);
        self.around(place, inner)
    }

    pub fn around(&mut self, place: usize, mut inner: NodeId) -> NodeId {
        for around in self.declared.path(place).into_iter().rev().skip(1) {
            let name = self.text(self.declared.states[around].case.name);
            inner = self.b.pat(Pat::Con {
                name,
                arguments: vec![inner],
            });
        }
        inner
    }

    /// The pattern of any value of a state that holds no others.
    pub fn any_of(&mut self, case: &Case) -> NodeId {
        let arguments = case.fields.iter().map(|_| self.b.pat(Pat::Wildcard));
        let arguments = arguments.collect();
        self.b.pat(Pat::Con {
            name: self.text(case.name),
            arguments,
        })
    }

    fn chosen(&mut self, rule: &Rule, place: usize) -> NodeId {
        let then = match &rule.outcome {
            Outcome::Reject(reason) => {
                let reason = self.hole(*reason);
                self.b.at(rule.whole);
                let denied = self.call("Machine.Denied", vec![reason]);
                let refused = self.call("Machine.Rejected", vec![denied]);
                self.moved(refused, None)
            }
            Outcome::Accept { next, .. } => self.taken_by(rule, place, next),
        };
        let Some(guard) = rule.guard else {
            return then;
        };
        let condition = self.hole(guard);
        self.b.at(rule.whole);
        let refused = self.refused("Machine.GuardFailed");
        let otherwise = self.call("Machine.Passed", vec![refused]);
        self.b.expr(Expr::If {
            condition,
            then,
            otherwise,
        })
    }

    /// The decision of a rule that accepts: work on leaving states reads the
    /// data before the rule, and work on entering them the data after it.
    fn taken_by(&mut self, rule: &Rule, place: usize, next: &Next) -> NodeId {
        let machine = self.declared;
        let Outcome::Accept { asks, .. } = &rule.outcome else {
            return self.name(STATE);
        };
        let leaves = machine.leaves().filter(|leaf| leaf.contains(&place));
        let (mut left, mut entered) = (Ways::new(), Ways::new());
        for leaf in leaves {
            let (to, kept) = machine.moved(self.block, &leaf, next);
            left.push((leaf.clone(), leaf[kept..].iter().rev().copied().collect()));
            entered.push((leaf, to[kept..].to_vec()));
        }
        let updates = next.updates();
        let mut bound = None;
        let data = if updates.is_empty() {
            DATA
        } else {
            let fields = self.fields(updates);
            self.b.at(rule.whole);
            let base = self.name(DATA);
            bound = Some(self.b.record_spread(base, fields));
            NEXT
        };
        let state = match next {
            Next::Stay(updates) if updates.is_empty() => {
                self.b.at(rule.whole).expr(Expr::Name(STATE.into()))
            }
            _ => {
                let phase = match next {
                    Next::Stay(_) => self.name(PHASE),
                    Next::Phase(target) | Next::Again(target) => self.phase_of(target),
                };
                self.b.at(rule.whole);
                let data = machine.data.is_some().then(|| self.name(data));
                self.made(phase, data)
            }
        };
        let [commands, raised] = [false, true].map(|raised| {
            let mut parts = Vec::new();
            self.b.at(rule.whole);
            parts.extend(self.work(LEAVE, &left, raised, DATA));
            if asks.iter().any(|ask| ask.raised.is_some() == raised) {
                parts.push(self.asked(rule.whole, asks, raised));
            }
            self.b.at(rule.whole);
            parts.extend(self.work(ENTER, &entered, raised, data));
            match parts.len() {
                0 => None,
                1 => parts.pop(),
                _ => Some(self.b.expr(Expr::Concat(parts))),
            }
        });
        let commands = commands.unwrap_or_else(|| self.b.expr(Expr::Items(Vec::new())));
        let decision = self.call("Machine.Accepted", vec![state, commands]);
        let body = self.moved(decision, raised);
        let Some(bound) = bound else { return body };
        let pattern = self.var(NEXT);
        self.matched(bound, pattern, body)
    }

    /// What the states of `ways` ask for: one list when it is the same in
    /// every active state, or a `match` over it.
    pub fn work(&mut self, action: &str, ways: &Ways, raised: bool, data: &str) -> Option<NodeId> {
        let machine = self.declared;
        let asks = |place: &usize| {
            let body = machine.states[*place].body.as_ref();
            let own = body.map(|body| {
                if action == ENTER {
                    &body.entry
                } else {
                    &body.exit
                }
            });
            (own.into_iter().flatten()).any(|ask| ask.raised.is_some() == raised)
        };
        let ways: Ways = (ways.iter())
            .map(|(leaf, states)| (leaf.clone(), states.iter().copied().filter(asks).collect()))
            .collect();
        let (_, first) = ways.first()?;
        if ways.iter().all(|(_, states)| states == first) {
            return self.one_way(action, first, raised, data);
        }
        let mut arms = Vec::new();
        for (leaf, states) in &ways {
            let Some(body) = self.one_way(action, states, raised, data) else {
                continue;
            };
            let Some(place) = leaf.last() else { continue };
            let own = self.any_of(&machine.states[*place].case);
            let pattern = self.around(*place, own);
            arms.push(Arm {
                pattern,
                guard: None,
                body,
            });
        }
        if arms.len() < machine.leaves().count() + machine.terminal.len() {
            let pattern = self.b.pat(Pat::Wildcard);
            let body = self.b.expr(Expr::Items(Vec::new()));
            arms.push(Arm {
                pattern,
                guard: None,
                body,
            });
        }
        let scrutinee = self.name(PHASE);
        Some(self.b.expr(Expr::Match { scrutinee, arms }))
    }

    /// `State$leaveDirty data ++ State$leaveOpen data`.
    fn one_way(
        &mut self,
        action: &str,
        states: &[usize],
        raised: bool,
        data: &str,
    ) -> Option<NodeId> {
        let machine = self.declared;
        let mut parts: Vec<NodeId> = (states.iter())
            .map(|place| {
                let name = self.text(machine.states[*place].case.name);
                let end = if raised { RAISED } else { "" };
                let name = format!("{action}{name}{end}");
                if machine.data.is_none() {
                    return self.name(&name);
                }
                let data = self.name(data);
                self.call(&name, vec![data])
            })
            .collect();
        match parts.len() {
            0 | 1 => parts.pop(),
            _ => Some(self.b.expr(Expr::Concat(parts))),
        }
    }

    /// `name arguments`, a type.
    pub fn applied(&mut self, name: &str, arguments: &[&str]) -> NodeId {
        let function = self.ty(name);
        let arguments = arguments.iter().map(|n| self.ty(n)).collect();
        self.b.ty(Ty::Apply {
            function,
            arguments,
        })
    }
}
