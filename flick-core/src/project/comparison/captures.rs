//! The capture row that the checker gives a constructor. Which fields share it
//! depends on which types are declared before that of the constructor, so two
//! equal declarations may have different schemes.

use crate::types::Type;

/// `scheme` of a constructor without the row that the checker bound last in it.
pub(super) fn without_hidden_row(scheme: &Type) -> Type {
    let Type::Forall {
        vars,
        constraints,
        body,
    } = scheme
    else {
        return scheme.clone();
    };
    let Some((last, written)) = vars.split_last() else {
        return scheme.clone();
    };
    let hidden = Type::Var(last.name.clone());
    // a row that is written as one variable is still a row
    let is_made = body.contains(&mut |part| {
        matches!(part, Type::Captured { captures, .. } | Type::Bounded { captures, .. }
            if **captures == hidden)
    });
    if !is_made {
        return scheme.clone();
    }
    let body = without_row(body, &hidden);
    if written.is_empty() && constraints.is_empty() {
        return body;
    }
    Type::Forall {
        vars: written.to_vec(),
        constraints: constraints.clone(),
        body: Box::new(body),
    }
}

fn without_row(ty: &Type, hidden: &Type) -> Type {
    match ty {
        Type::Captured { ty, captures, .. } | Type::Bounded { ty, captures }
            if **captures == *hidden =>
        {
            without_row(ty, hidden)
        }
        Type::Row(row) => {
            let mut row = row.clone();
            row.entries.retain(|(_, held)| held != hidden);
            Type::Row(row).map_children(&mut |part| without_row(part, hidden))
        }
        _ => ty.map_children(&mut |part| without_row(part, hidden)),
    }
}
