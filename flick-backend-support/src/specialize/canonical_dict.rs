//! Canonical statically known dictionary evidence representation.

use flick_ir::Dict;
use serde::{Deserialize, Serialize};

use crate::dict_norm::{InstanceLookup, NoInstanceLookup, NormLimits, normalize_dict};

/// Canonical, `Ord`-implementing projection of a statically known [`Dict`].
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum CanonicalDict {
    Instance {
        module: String,
        name: String,
        args: Vec<CanonicalDict>,
    },
    Super {
        dict: Box<CanonicalDict>,
        class: String,
    },
    Structural {
        class: String,
        fields: Vec<CanonicalDict>,
    },
    Primitive {
        constraint: String,
        labels: Vec<String>,
    },
    Site {
        place: String,
        definition: String,
    },
    /// Closed quantified dictionary abstraction represented canonically with
    /// De Bruijn-indexed [`CanonicalDict::Bound`] variables.
    Lambda {
        arity: usize,
        body: Box<CanonicalDict>,
    },
    /// De Bruijn index (`0` = innermost-rightmost binder) referencing an
    /// enclosing [`CanonicalDict::Lambda`] parameter.
    Bound(usize),
    /// Residual application inside a [`CanonicalDict::Lambda`] body; never
    /// produced at top level where an unreduced `Dict::Apply` remains dynamic.
    Apply {
        func: Box<CanonicalDict>,
        args: Vec<CanonicalDict>,
    },
}

impl CanonicalDict {
    /// Converts `dict` into a [`CanonicalDict`] iff its normalized form is
    /// lexically closed and statically known (contains no free `Given`,
    /// `Opened`, `Field`, `Value`, top-level unreduced `Apply`, or `Error`).
    ///
    /// Performs bounded capture-avoiding beta normalization without instance
    /// lookup. Use [`Self::from_static_with`] when instance superclass
    /// definitions are available.
    pub fn from_static(dict: &Dict) -> Option<CanonicalDict> {
        Self::from_static_with(dict, &NoInstanceLookup)
    }

    /// Normalizes `dict` against `lookup` (bounded beta reduction and
    /// construction-pure superclass projection) and converts it into a
    /// [`CanonicalDict`] iff the normalized tree is lexically closed and
    /// statically known.
    /// Returns `true` for leaf dictionaries that require no normalization when `dict_env` is empty.
    pub fn is_already_normal(dict: &Dict) -> bool {
        matches!(
            dict,
            Dict::Given(_)
                | Dict::Field(_)
                | Dict::Value { .. }
                | Dict::Primitive { .. }
                | Dict::Opened { .. }
                | Dict::Site { .. }
                | Dict::Error
        ) || matches!(dict, Dict::Instance { args, .. } if args.is_empty())
    }

    /// Converts an already-normalized [`Dict`] without re-running `normalize_dict`.
    pub fn from_normalized(dict: &Dict) -> Option<CanonicalDict> {
        let mut bound = Vec::new();
        Self::from_static_inner(dict, &mut bound)
    }

    pub fn from_static_with(dict: &Dict, lookup: &dyn InstanceLookup) -> Option<CanonicalDict> {
        let normalized = normalize_dict(dict, lookup, NormLimits::default());
        Self::from_normalized(&normalized.dict)
    }

    fn from_static_inner<'a>(dict: &'a Dict, bound: &mut Vec<&'a str>) -> Option<CanonicalDict> {
        match dict {
            Dict::Instance { module, name, args } => {
                let args = args
                    .iter()
                    .map(|a| Self::from_static_inner(a, bound))
                    .collect::<Option<Vec<_>>>()?;
                Some(CanonicalDict::Instance {
                    module: module.clone(),
                    name: name.clone(),
                    args,
                })
            }
            Dict::Super { dict, class } => Some(CanonicalDict::Super {
                dict: Box::new(Self::from_static_inner(dict, bound)?),
                class: class.clone(),
            }),
            Dict::Structural { class, fields } => {
                let fields = fields
                    .iter()
                    .map(|f| Self::from_static_inner(f, bound))
                    .collect::<Option<Vec<_>>>()?;
                Some(CanonicalDict::Structural {
                    class: class.clone(),
                    fields,
                })
            }
            Dict::Primitive { constraint, labels } => Some(CanonicalDict::Primitive {
                constraint: constraint.clone(),
                labels: labels.clone(),
            }),
            Dict::Given(name) => bound
                .iter()
                .rev()
                .position(|b| *b == name.as_str())
                .map(CanonicalDict::Bound),
            Dict::Lambda { params, body } => {
                let mark = bound.len();
                bound.extend(params.iter().map(String::as_str));
                let body = Self::from_static_inner(body, bound)?;
                bound.truncate(mark);
                Some(CanonicalDict::Lambda {
                    arity: params.len(),
                    body: Box::new(body),
                })
            }
            Dict::Apply { func, args } => {
                // Only permit unreduced `Apply` inside a `Lambda` where a bound
                // quantified parameter may block reduction; a top-level
                // unreduced `Apply` stays dynamic to preserve evaluation order
                // and fallback boundaries.
                if bound.is_empty() {
                    return None;
                }
                let func = Self::from_static_inner(func, bound)?;
                let args = args
                    .iter()
                    .map(|a| Self::from_static_inner(a, bound))
                    .collect::<Option<Vec<_>>>()?;
                Some(CanonicalDict::Apply {
                    func: Box::new(func),
                    args,
                })
            }
            // Call-site metadata varies per source location; keep it runtime so
            // `CallSite =>` helpers never proliferate one specialization per call site.
            Dict::Site { .. }
            | Dict::Value { .. }
            | Dict::Opened { .. }
            | Dict::Field(_)
            | Dict::Error => None,
        }
    }

    /// Reconstructs the corresponding [`Dict`].
    pub fn to_dict(&self) -> Dict {
        self.to_dict_at(0)
    }

    fn to_dict_at(&self, depth: usize) -> Dict {
        match self {
            CanonicalDict::Instance { module, name, args } => Dict::Instance {
                module: module.clone(),
                name: name.clone(),
                args: args.iter().map(|a| a.to_dict_at(depth)).collect(),
            },
            CanonicalDict::Super { dict, class } => Dict::Super {
                dict: Box::new(dict.to_dict_at(depth)),
                class: class.clone(),
            },
            CanonicalDict::Structural { class, fields } => Dict::Structural {
                class: class.clone(),
                fields: fields.iter().map(|f| f.to_dict_at(depth)).collect(),
            },
            CanonicalDict::Primitive { constraint, labels } => Dict::Primitive {
                constraint: constraint.clone(),
                labels: labels.clone(),
            },
            CanonicalDict::Site { place, definition } => Dict::Site {
                place: place.clone(),
                definition: definition.clone(),
            },
            CanonicalDict::Lambda { arity, body } => {
                let params = (depth..depth + arity).map(|i| format!("$q{i}")).collect();
                Dict::Lambda {
                    params,
                    body: Box::new(body.to_dict_at(depth + arity)),
                }
            }
            CanonicalDict::Bound(idx) => {
                let slot = depth.saturating_sub(1).saturating_sub(*idx);
                Dict::Given(format!("$q{slot}"))
            }
            CanonicalDict::Apply { func, args } => Dict::Apply {
                func: Box::new(func.to_dict_at(depth)),
                args: args.iter().map(|a| a.to_dict_at(depth)).collect(),
            },
        }
    }

    /// Deterministic human-readable representation for canonical mangling.
    pub fn canonical_text(&self) -> String {
        match self {
            CanonicalDict::Instance { module, name, args } => {
                if args.is_empty() {
                    format!("I({module}.{name})")
                } else {
                    let parts: Vec<String> = args.iter().map(Self::canonical_text).collect();
                    format!("I({module}.{name}[{}])", parts.join(","))
                }
            }
            CanonicalDict::Super { dict, class } => {
                format!("Sup({},{class})", dict.canonical_text())
            }
            CanonicalDict::Structural { class, fields } => {
                let parts: Vec<String> = fields.iter().map(Self::canonical_text).collect();
                format!("Str({class}[{}])", parts.join(","))
            }
            CanonicalDict::Primitive { constraint, labels } => {
                format!("Prim({constraint}[{}])", labels.join(","))
            }
            CanonicalDict::Site { place, definition } => format!("Site({place},{definition})"),
            CanonicalDict::Lambda { arity, body } => {
                format!("Lam({arity};{})", body.canonical_text())
            }
            CanonicalDict::Bound(idx) => format!("B({idx})"),
            CanonicalDict::Apply { func, args } => {
                let parts: Vec<String> = args.iter().map(Self::canonical_text).collect();
                format!("App({}[{}])", func.canonical_text(), parts.join(","))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use super::*;

    use crate::dict_norm::InstanceSummary;

    struct TestLookup(BTreeMap<(String, String), InstanceSummary>);

    impl InstanceLookup for TestLookup {
        fn lookup_instance(&self, module: &str, name: &str) -> Option<InstanceSummary> {
            self.0.get(&(module.to_owned(), name.to_owned())).cloned()
        }
    }

    #[test]
    fn canonical_dict_normalizes_quantified_lambda_apply_and_round_trips() {
        let base = Dict::Instance {
            module: "Trans".into(),
            name: "Monad Identity".into(),
            args: vec![],
        };
        let redex = Dict::Apply {
            func: Box::new(Dict::Lambda {
                params: vec!["$q0".into()],
                body: Box::new(Dict::Instance {
                    module: "Trans".into(),
                    name: "Monad (ReaderT r m)".into(),
                    args: vec![Dict::Given("$q0".into())],
                }),
            }),
            args: vec![base.clone()],
        };
        let canon = CanonicalDict::from_static(&redex).expect("beta-reducible redex is static");
        assert_eq!(
            canon,
            CanonicalDict::Instance {
                module: "Trans".into(),
                name: "Monad (ReaderT r m)".into(),
                args: vec![CanonicalDict::Instance {
                    module: "Trans".into(),
                    name: "Monad Identity".into(),
                    args: vec![],
                }],
            }
        );

        let mut map = BTreeMap::new();
        map.insert(
            ("Trans".into(), "QuantTrans ReaderT".into()),
            InstanceSummary {
                context: vec![],
                supers: vec![(
                    "Monad".into(),
                    Dict::Lambda {
                        params: vec!["$q0".into()],
                        body: Box::new(Dict::Instance {
                            module: "Trans".into(),
                            name: "Monad (ReaderT r m)".into(),
                            args: vec![Dict::Given("$q0".into())],
                        }),
                    },
                )],
                construction_pure: true,
            },
        );
        let lookup = TestLookup(map);
        let super_apply = Dict::Apply {
            func: Box::new(Dict::Super {
                dict: Box::new(Dict::Instance {
                    module: "Trans".into(),
                    name: "QuantTrans ReaderT".into(),
                    args: vec![],
                }),
                class: "Monad".into(),
            }),
            args: vec![base],
        };
        assert_eq!(
            CanonicalDict::from_static_with(&super_apply, &lookup),
            Some(canon)
        );
    }

    #[test]
    fn canonical_dict_lambda_is_alpha_canonical_and_rejects_dynamic_or_top_apply() {
        let lam_a = Dict::Lambda {
            params: vec!["a".into(), "b".into()],
            body: Box::new(Dict::Instance {
                module: "M".into(),
                name: "F".into(),
                args: vec![Dict::Given("a".into()), Dict::Given("b".into())],
            }),
        };
        let lam_x = Dict::Lambda {
            params: vec!["x".into(), "y".into()],
            body: Box::new(Dict::Instance {
                module: "M".into(),
                name: "F".into(),
                args: vec![Dict::Given("x".into()), Dict::Given("y".into())],
            }),
        };
        let lam_swapped = Dict::Lambda {
            params: vec!["x".into(), "y".into()],
            body: Box::new(Dict::Instance {
                module: "M".into(),
                name: "F".into(),
                args: vec![Dict::Given("y".into()), Dict::Given("x".into())],
            }),
        };
        let ca = CanonicalDict::from_static(&lam_a).expect("closed lambda");
        let cx = CanonicalDict::from_static(&lam_x).expect("closed lambda");
        let cs = CanonicalDict::from_static(&lam_swapped).expect("closed lambda");
        assert_eq!(ca, cx);
        assert_eq!(ca.canonical_text(), cx.canonical_text());
        assert_ne!(ca, cs);
        assert_ne!(ca.canonical_text(), cs.canonical_text());
        assert_eq!(CanonicalDict::from_static(&ca.to_dict()), Some(ca));

        // Higher-order closed lambda containing an internal Apply over a bound param.
        let ho = Dict::Lambda {
            params: vec!["$q0".into()],
            body: Box::new(Dict::Apply {
                func: Box::new(Dict::Given("$q0".into())),
                args: vec![Dict::Instance {
                    module: "M".into(),
                    name: "Base".into(),
                    args: vec![],
                }],
            }),
        };
        let cho = CanonicalDict::from_static(&ho).expect("closed HO lambda");
        assert_eq!(CanonicalDict::from_static(&cho.to_dict()), Some(cho));

        // Top-level unreduced Apply must remain dynamic (returns None).
        let unreduced_top = Dict::Apply {
            func: Box::new(Dict::Super {
                dict: Box::new(Dict::Instance {
                    module: "M".into(),
                    name: "Unknown".into(),
                    args: vec![],
                }),
                class: "Monad".into(),
            }),
            args: vec![Dict::Instance {
                module: "M".into(),
                name: "Base".into(),
                args: vec![],
            }],
        };
        assert_eq!(CanonicalDict::from_static(&unreduced_top), None);

        // Dynamic evidence and free givens must return None (even inside Lambda).
        for dyn_dict in [
            Dict::Given("free".into()),
            Dict::Field("f0".into()),
            Dict::Value {
                module: "M".into(),
                name: "dyn_d".into(),
            },
            Dict::Opened {
                binder: "m".into(),
                field: "d".into(),
            },
            Dict::Error,
        ] {
            assert_eq!(CanonicalDict::from_static(&dyn_dict), None);
            let wrapped = Dict::Lambda {
                params: vec!["$q0".into()],
                body: Box::new(dyn_dict),
            };
            assert_eq!(CanonicalDict::from_static(&wrapped), None);
        }
    }
}
