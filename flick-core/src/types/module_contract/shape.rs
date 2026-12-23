fn param_ownership_matches(
    len: usize,
    required: &[super::Ownership],
    found: &[super::Ownership],
) -> bool {
    (0..len).all(|i| {
        required
            .get(i)
            .copied()
            .unwrap_or(super::Ownership::Unrestricted)
            == found
                .get(i)
                .copied()
                .unwrap_or(super::Ownership::Unrestricted)
    })
}

fn shape_matches(
    expected: &TypeDef,
    found: &TypeDef,
    methods: &[(String, Type)],
    actual: &Interface,
    class_name: &str,
    same: &impl Fn(&Type, &Type) -> bool,
    same_in: &impl Fn(&[String], &Type, &[String], &Type) -> bool,
) -> bool {
    match (&expected.form, &found.form) {
        (
            Form::Class {
                params: required_params,
                param_ownership: required_ownership,
                supers: required_supers,
                fundeps: required_fundeps,
                ..
            },
            Form::Class {
                params,
                param_ownership,
                supers,
                fundeps,
                ..
            },
        ) => {
            required_params.len() == params.len()
                && param_ownership_matches(
                    required_params.len(),
                    required_ownership,
                    param_ownership,
                )
                && required_fundeps == fundeps
                && required_supers.iter().all(|required| {
                    supers
                        .iter()
                        .any(|provided| same_in(required_params, required, params, provided))
                })
                && methods.iter().all(|(name, ty)| {
                    actual.exports.iter().any(|e| {
                        e.parent.as_deref() == Some(class_name)
                            && e.entity.name == *name
                            && e.scheme.as_ref().is_some_and(|found| same(ty, found))
                    })
                })
        }
        (
            Form::Service {
                params: required_params,
                operations: required,
                ..
            },
            Form::Service {
                params, operations, ..
            },
        ) => {
            required_params.len() == params.len()
                && required.iter().all(|op| {
                    operations.iter().any(|provided| {
                        op.name == provided.name
                            && same_in(required_params, &op.ty, params, &provided.ty)
                    })
                })
        }
        _ => false,
    }
}

pub(super) fn expand_actual(ty: &Type, actual: &Interface, fuel: usize) -> Type {
    if fuel == 0 {
        return ty.clone();
    }
    let (head, args) = ty.spine();
    if let Type::Con { module, name } = head
        && let Some(export) = find_type(actual, module, name)
        && export.entity.module == *module
        && let Some(TypeDef {
            form: Form::Alias { params, body, .. },
            ..
        }) = export.definition.as_deref()
        && params.len() == args.len()
    {
        let replacements: Vec<_> = params
            .iter()
            .cloned()
            .zip(args.into_iter().cloned())
            .collect();
        return expand_actual(&body.substitute(&replacements), actual, fuel - 1);
    }
    ty.map_children(&mut |child| expand_actual(child, actual, fuel - 1))
}

fn find_type<'a>(actual: &'a Interface, module: &str, name: &str) -> Option<&'a Export> {
    actual
        .find(Namespace::Type, name)
        .filter(|e| e.entity.module == module)
        .or_else(|| {
            actual
                .modules
                .values()
                .find_map(|child| find_type(child, module, name))
        })
}
