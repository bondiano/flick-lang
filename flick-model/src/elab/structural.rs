//! Built-in structural instance resolution for `Prelude.{Eq, Ord, Hash, Show}`
//! on tuples and closed records, with strict quantified-overlap detection and
//! deferral under unresolved metavariables (`docs/formal/elaboration.md` §2.3).

use std::rc::Rc;

use super::MetaEnv;
use super::matching::{HeadMatch, TriMatch, given_serves_tri, match_head_tri};
use super::sub::strip_outer_caps;
use super::{ClosedGivens, Constraint, ElabError, InstanceDecl, entail_inner};
use crate::decls::Decls;
use crate::syntax::{Path, Term};
use crate::types::{Type, Var};

/// Built-in classes with compiler-owned structural instances on tuples and
/// closed records (`docs/formal/elaboration.md` §2.3).
const STRUCTURAL_CLASSES: &[&str] = &["Eq", "Ord", "Hash", "Show"];

fn is_structural_class(class: &Path) -> bool {
    &*class.module == "Prelude" && STRUCTURAL_CLASSES.contains(&&*class.name)
}

pub(super) enum StructuralShape {
    Fields(Vec<Type>),
    OpenMeta,
    OpenRigid,
}

pub(super) fn structural_shape(query: &Constraint) -> Option<StructuralShape> {
    if !is_structural_class(&query.class) || query.args.len() != 1 {
        return None;
    }
    match strip_outer_caps(&query.args[0]) {
        Type::Tuple(ts) => Some(StructuralShape::Fields(ts.to_vec())),
        Type::Record(f) => Some(match f.tail {
            None => StructuralShape::Fields(f.fields.values().cloned().collect()),
            Some(Var::Meta(_)) => StructuralShape::OpenMeta,
            Some(Var::Named(_)) => StructuralShape::OpenRigid,
        }),
        _ => None,
    }
}

pub(super) fn entail_structural(
    decls: &Decls,
    givens: &ClosedGivens,
    instances: &[InstanceDecl],
    query: &Constraint,
    shape: StructuralShape,
    metas: &mut MetaEnv,
    depth: usize,
) -> Result<Term, ElabError> {
    let mut quant_conflicts: Vec<Path> = Vec::new();
    let mut unknown = false;
    for q in &givens.quant {
        match match_head_tri(decls, &q.vars, &q.head, query) {
            HeadMatch::Yes(_) => quant_conflicts.push(Path::new("$quant", &q.head.class.name)),
            HeadMatch::Unknown => unknown = true,
            HeadMatch::No => {}
        }
    }
    if !quant_conflicts.is_empty() {
        if givens
            .atomic
            .iter()
            .any(|(_, g)| given_serves_tri(decls, query, g) == TriMatch::Unknown)
        {
            return Err(ElabError::Stuck(query.clone()));
        }
        quant_conflicts.push(Path::new("$structural", &query.class.name));
        return Err(ElabError::Ambiguous(query.clone(), quant_conflicts));
    }
    if unknown {
        return Err(ElabError::Stuck(query.clone()));
    }
    let items = match shape {
        StructuralShape::Fields(items) => items,
        StructuralShape::OpenMeta => return Err(ElabError::Stuck(query.clone())),
        StructuralShape::OpenRigid => return Err(ElabError::NoInstance(query.clone())),
    };
    let mut fields = Vec::with_capacity(items.len());
    let mut stuck = false;
    for item in items {
        let field_q = Constraint::new(query.class.clone(), vec![item]);
        match entail_inner(decls, givens, instances, &field_q, metas, depth + 1) {
            Ok(term) => fields.push(term),
            Err(ElabError::Stuck(_)) => stuck = true,
            Err(other) => return Err(other),
        }
    }
    if stuck {
        return Err(ElabError::Stuck(query.clone()));
    }
    Ok(Term::Structural(query.class.name.clone(), Rc::from(fields)))
}
