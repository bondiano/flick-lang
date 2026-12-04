//! The module's types once the bodies of its `type let`s are known. The
//! types of a module are converted before those bodies, so a constructor
//! or an alias that applies a `type let` holds the call as written; here
//! each such call reduces, as it would have where it is written.

use crate::types::Checker;
use crate::types::env::Form;
use crate::types::ty::{Index, Type};

use super::eval::{self, Fuel};

impl Checker<'_> {
    pub(in crate::types) fn reduce_declared_types(&mut self) {
        let values: Vec<_> = self
            .env
            .own_values()
            .filter(|(_, ty)| has_call(ty))
            .map(|(entity, ty)| (entity.clone(), ty.clone()))
            .collect();
        for (entity, ty) in values {
            let reduced = self.reduce_calls(&ty);
            self.env.set_value(entity, reduced);
        }
        let aliases: Vec<_> = self
            .env
            .own_types()
            .filter_map(|(name, def)| match &def.form {
                Form::Alias { body, .. } if has_call(body) => Some((name.to_owned(), body.clone())),
                _ => None,
            })
            .collect();
        for (name, body) in aliases {
            let reduced = self.reduce_calls(&body);
            if let Some(def) = self.env.type_def_mut(&name)
                && let Form::Alias { body, .. } = &mut def.form
            {
                *body = reduced;
            }
        }
    }

    /// `ty` with every type-level call in it reduced as far as it goes.
    pub(in crate::types) fn reduce_calls(&self, ty: &Type) -> Type {
        if let Type::Index(index) = ty
            && matches!(**index, Index::Apply { .. })
        {
            let mut fuel = Fuel::new(eval::STEPS);
            if let Ok(reduced) = self.normalize_index(ty, &mut fuel)
                && reduced != *ty
            {
                return self.reduce_calls(&reduced);
            }
        }
        ty.map_children(&mut |child| self.reduce_calls(child))
    }
}

fn has_call(ty: &Type) -> bool {
    ty.contains(&mut |t| matches!(t, Type::Index(i) if matches!(**i, Index::Apply { .. })))
}
