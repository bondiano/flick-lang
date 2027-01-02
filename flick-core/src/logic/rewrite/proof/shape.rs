//! Whether the parts of a graph fit together, and the names in each scope.

use std::rc::Rc;

use flick_ir::Lit;

use super::{Graph, MAX_DEPTH, MAX_EDGES, MAX_LOCALS, MAX_NODES, Malformed, Node, Scope, Step};
use crate::logic::{Literal, Pat};

type Names = Vec<Rc<str>>;

fn invalid<T>(why: &'static str) -> Result<T, Malformed> {
    Err(Malformed::Invalid(why))
}

pub(super) fn limit(n: usize, most: usize, what: &'static str) -> Result<(), Malformed> {
    if n > most {
        return Err(Malformed::Limit(what));
    }
    Ok(())
}

impl Scope {
    /// The scope around it.
    pub(super) fn outer(&self) -> Option<usize> {
        match self {
            Self::Given { .. } => None,
            Self::Local { outer, .. } | Self::Case { outer, .. } => Some(*outer),
        }
    }
}

/// The place of `name` in `names`: the innermost one is the one in force.
pub(super) fn level(names: &[Rc<str>], name: &str) -> Result<usize, Malformed> {
    let found = names.iter().rposition(|n| &**n == name);
    found.ok_or(Malformed::Invalid("a scope does not bind this local"))
}

/// The locals of each scope, once all that does not need a program is checked:
/// that no scope and no step is inside itself, that every step is used where it
/// holds, and the limits.
pub(super) fn check(graph: &Graph) -> Result<Vec<Names>, Malformed> {
    limit(graph.nodes.len(), MAX_NODES, "steps")?;
    limit(graph.scopes.len(), MAX_NODES, "scopes")?;
    let mut names: Vec<Names> = Vec::with_capacity(graph.scopes.len());
    for scope in &graph.scopes {
        let own = locals(graph, &names, scope)?;
        limit(own.len(), MAX_LOCALS, "locals")?;
        names.push(own);
    }
    let mut depths: Vec<usize> = Vec::with_capacity(graph.nodes.len());
    let mut edges = 0;
    for node in &graph.nodes {
        if node.scope >= graph.scopes.len() {
            return invalid("a step is in no scope");
        }
        let premises = node.step.premises();
        edges += premises.len();
        limit(edges, MAX_EDGES, "uses of steps")?;
        if premises.iter().any(|p| *p >= depths.len()) {
            return invalid("a step uses one that is not before it");
        }
        if !placed(graph, node) {
            return invalid("a step uses one outside the scope where it holds");
        }
        let below = premises.iter().map(|p| depths[*p]).max();
        let depth = below.map_or(1, |below| below + 1);
        limit(depth, MAX_DEPTH, "steps that follow from each other")?;
        depths.push(depth);
    }
    match graph.nodes.last() {
        Some(last) if last.scope == 0 => Ok(names),
        _ => invalid("the last step is not about the whole region"),
    }
}

/// The locals of `scope`, which comes after those of `names`.
fn locals(graph: &Graph, names: &[Names], scope: &Scope) -> Result<Names, Malformed> {
    let Some(outer) = scope.outer() else {
        let Scope::Given { locals, .. } = scope else {
            unreachable!("only the given scope has none around it");
        };
        if !names.is_empty() {
            return invalid("only the first scope is given by the place");
        }
        return Ok(locals.iter().map(|(name, _)| name.clone()).collect());
    };
    let Some(around) = names.get(outer) else {
        return invalid("a scope is inside one that is not before it");
    };
    let mut own = around.clone();
    match scope {
        Scope::Given { .. } => {}
        Scope::Local { name, .. } => own.push(name.clone()),
        Scope::Case { local, case, .. } => {
            let split = level(around, local)?;
            let mut at = Some(outer);
            while let Some(i) = at {
                if let Scope::Case { outer, local, .. } = &graph.scopes[i]
                    && level(&names[*outer], local)? == split
                {
                    return invalid("a local has two forms in one scope");
                }
                at = graph.scopes[i].outer();
            }
            own.extend(fields(case)?);
        }
    }
    Ok(own)
}

/// The names that `case` gives to the fields.
pub(super) fn fields(case: &Pat) -> Result<Names, Malformed> {
    let why = "a case is `true`, `false`, or a constructor with a name for each field";
    match case {
        Pat::Lit(Literal(Lit::Bool(_))) => Ok(Vec::new()),
        Pat::Con(constructor, fields) if constructor.arity == fields.len() => (fields.iter())
            .map(|field| match field {
                Pat::Bind(name) => Ok(name.clone()),
                _ => invalid(why),
            })
            .collect(),
        _ => invalid(why),
    }
}

/// Whether each step that `node` uses holds in its scope, or is in the scope
/// that its rule opens.
fn placed(graph: &Graph, node: &Node) -> bool {
    let scope = |p: &usize| &graph.scopes[graph.nodes[*p].scope];
    match &node.step {
        Step::Pointwise(p) => {
            matches!(scope(p), Scope::Local { outer, .. } if *outer == node.scope)
        }
        Step::Cases(arms) => {
            let form = |p| match scope(p) {
                Scope::Case { outer, local, .. } if *outer == node.scope => Some(local),
                _ => None,
            };
            let first = arms.first().and_then(form);
            first.is_some() && arms.iter().all(|arm| form(arm) == first)
        }
        step => step.premises().iter().all(|p| {
            let (wanted, mut at) = (graph.nodes[*p].scope, Some(node.scope));
            while let Some(i) = at {
                if i == wanted {
                    return true;
                }
                at = graph.scopes[i].outer();
            }
            false
        }),
    }
}
