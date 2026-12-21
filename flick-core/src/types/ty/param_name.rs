//! Documentation-only parameter name carried on [`super::Type::Fun`].
//! Transparent to type equality and hashing so `(a : T) -> U` and `T -> U` are
//! identical types everywhere in the checker.

use std::hash::{Hash, Hasher};

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(transparent)]
pub struct ParamName(pub Option<Box<str>>);

impl ParamName {
    pub fn none() -> Self {
        Self(None)
    }

    pub fn some(name: impl Into<String>) -> Self {
        Self(Some(name.into().into_boxed_str()))
    }

    pub fn as_deref(&self) -> Option<&str> {
        self.0.as_deref()
    }

    pub fn is_none(&self) -> bool {
        self.0.is_none()
    }
}

impl PartialEq for ParamName {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl Eq for ParamName {}

use super::{Effects, Type};

impl Hash for ParamName {
    fn hash<H: Hasher>(&self, _state: &mut H) {}
}

impl Type {
    /// Returns `self` with all documentation-only parameter names cleared.
    #[must_use]
    pub fn strip_param_names(&self) -> Type {
        match self {
            Type::Fun {
                param,
                effects,
                stage,
                result,
                ..
            } => Type::Fun {
                param_name: ParamName::none(),
                param: Box::new(param.strip_param_names()),
                effects: effects.as_ref().map(|e| {
                    Box::new(Effects {
                        services: e.services.strip_param_names(),
                        errors: e.errors.strip_param_names(),
                        sync: e.sync,
                        direct: e.direct,
                        provides: e.provides.as_ref().map(Type::strip_param_names),
                        widened_from_pure: e.widened_from_pure,
                        written: e.written.clone(),
                    })
                }),
                stage: *stage,
                result: Box::new(result.strip_param_names()),
            },
            other => other.map_children(&mut Type::strip_param_names),
        }
    }
}
