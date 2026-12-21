//! Declaration-node conversions for [`wit_arena_conversions!`].
//!
//! [`wit_arena_conversions!`]: crate::wit_arena_conversions

/// `to_decl` and `from_decl`, where `w`, `to_span` and `from_span` of
/// [`wit_conversions!`](crate::wit_conversions) are in scope.
#[macro_export]
#[doc(hidden)]
macro_rules! wit_arena_decl_conversions {
    () => {
        fn to_operation(op: $crate::Operation) -> w::Operation {
            w::Operation {
                modifier: op.modifier.map(|m| match m {
                    $crate::OpModifier::Tail => w::OpModifier::Tail,
                    $crate::OpModifier::Abort => w::OpModifier::Abort,
                    $crate::OpModifier::Control => w::OpModifier::Control,
                }),
                name: op.name,
                ty: op.ty,
            }
        }

        fn from_operation(op: w::Operation) -> $crate::Operation {
            $crate::Operation {
                modifier: op.modifier.map(|m| match m {
                    w::OpModifier::Tail => $crate::OpModifier::Tail,
                    w::OpModifier::Abort => $crate::OpModifier::Abort,
                    w::OpModifier::Control => $crate::OpModifier::Control,
                }),
                name: op.name,
                ty: op.ty,
            }
        }

        #[allow(clippy::too_many_lines)]
        fn to_decl(d: $crate::Decl) -> w::Decl {
            match d {
                $crate::Decl::Let {
                    name,
                    params,
                    ty,
                    body,
                    rec,
                } => w::Decl::Let(w::LetDecl {
                    name,
                    params,
                    ty,
                    body,
                    rec,
                }),
                $crate::Decl::Signature { name, ty } => {
                    w::Decl::Signature(w::Signature { name, ty })
                }
                $crate::Decl::Alias { name, params, ty } => {
                    w::Decl::Alias(w::Alias { name, params, ty })
                }
                $crate::Decl::Adt {
                    name,
                    params,
                    cases,
                    deriving,
                    unboxed,
                } => w::Decl::Adt(w::Adt {
                    name,
                    params,
                    cases: cases
                        .into_iter()
                        .map(|c| w::Case {
                            name: c.name,
                            fields: c.fields,
                        })
                        .collect(),
                    deriving,
                    unboxed,
                }),
                $crate::Decl::Instance {
                    context,
                    head,
                    members,
                } => w::Decl::Instance(w::Instance {
                    context,
                    head,
                    members,
                }),
                $crate::Decl::Group(d) => w::Decl::Group(d),
                $crate::Decl::Hole(s) => w::Decl::Hole(to_span(s)),
                $crate::Decl::Doc { text, decl } => w::Decl::Doc(w::Doc { text, decl }),
                $crate::Decl::Checked { by, decl } => w::Decl::Checked(w::Checked { by, decl }),
                $crate::Decl::Invariant {
                    check,
                    value,
                    prove,
                    decl,
                } => w::Decl::Invariant(w::Invariant {
                    check,
                    value,
                    prove,
                    decl,
                }),
                $crate::Decl::Service {
                    name,
                    params,
                    operations,
                    effect,
                } => w::Decl::Service(w::ServiceDecl {
                    name,
                    params,
                    operations: operations.into_iter().map(to_operation).collect(),
                    effect,
                }),
                $crate::Decl::Error {
                    name,
                    params,
                    fields,
                    deriving,
                } => w::Decl::Error(w::ErrorDecl {
                    name,
                    params,
                    fields,
                    deriving,
                }),
                $crate::Decl::Class {
                    context,
                    name,
                    params,
                    fundeps,
                    members,
                } => w::Decl::Class(w::ClassDecl {
                    context,
                    name,
                    params,
                    fundeps: fundeps
                        .into_iter()
                        .map(|f| w::Fundep {
                            from: f.from,
                            to: f.to,
                        })
                        .collect(),
                    members,
                }),
            }
        }

        #[allow(clippy::too_many_lines)]
        fn from_decl(d: w::Decl) -> $crate::Decl {
            match d {
                w::Decl::Let(l) => $crate::Decl::Let {
                    name: l.name,
                    params: l.params,
                    ty: l.ty,
                    body: l.body,
                    rec: l.rec,
                },
                w::Decl::Signature(s) => $crate::Decl::Signature {
                    name: s.name,
                    ty: s.ty,
                },
                w::Decl::Alias(a) => $crate::Decl::Alias {
                    name: a.name,
                    params: a.params,
                    ty: a.ty,
                },
                w::Decl::Adt(a) => $crate::Decl::Adt {
                    name: a.name,
                    params: a.params,
                    cases: a
                        .cases
                        .into_iter()
                        .map(|c| $crate::Case {
                            name: c.name,
                            fields: c.fields,
                        })
                        .collect(),
                    deriving: a.deriving,
                    unboxed: a.unboxed,
                },
                w::Decl::Instance(i) => $crate::Decl::Instance {
                    context: i.context,
                    head: i.head,
                    members: i.members,
                },
                w::Decl::Group(d) => $crate::Decl::Group(d),
                w::Decl::Hole(s) => $crate::Decl::Hole(from_span(s)),
                w::Decl::Doc(d) => $crate::Decl::Doc {
                    text: d.text,
                    decl: d.decl,
                },
                w::Decl::Checked(c) => $crate::Decl::Checked {
                    by: c.by,
                    decl: c.decl,
                },
                w::Decl::Invariant(i) => $crate::Decl::Invariant {
                    check: i.check,
                    value: i.value,
                    prove: i.prove,
                    decl: i.decl,
                },
                w::Decl::Service(s) => $crate::Decl::Service {
                    name: s.name,
                    params: s.params,
                    operations: s.operations.into_iter().map(from_operation).collect(),
                    effect: s.effect,
                },
                w::Decl::Error(e) => $crate::Decl::Error {
                    name: e.name,
                    params: e.params,
                    fields: e.fields,
                    deriving: e.deriving,
                },
                w::Decl::Class(c) => $crate::Decl::Class {
                    context: c.context,
                    name: c.name,
                    params: c.params,
                    fundeps: c
                        .fundeps
                        .into_iter()
                        .map(|f| $crate::Fundep {
                            from: f.from,
                            to: f.to,
                        })
                        .collect(),
                    members: c.members,
                },
            }
        }
    };
}
