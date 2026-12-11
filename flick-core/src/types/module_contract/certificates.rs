/// The value type that can supply a constraint's dictionary.
pub(super) fn dictionary_type(head: &Type) -> Option<Type> {
    let (class, args) = head.spine();
    let dictionary = match class {
        Type::Con { module, name } => Type::con(module, &format!("{name}$Dict")),
        Type::Var(name) => Type::Var(format!("{name}$Dict")),
        _ => return None,
    };
    Some(Type::apps(dictionary, args.into_iter().cloned()))
}

/// What fails of `proof name where lawful head from value` at `actual`: the
/// module must declare the proof `name` of a bundle of the class and types
/// of `head` about the very value it exports as `from`. A shared class head
/// or builder makes no certificate of another value valid for this one.
/// Whether the proof checks is decided where the contract is used.
fn certificate_mismatch(
    actual: &Interface,
    name: &str,
    head: &Type,
    from: &str,
    same: &dyn Fn(&Type, &Type) -> bool,
) -> Option<Mismatch> {
    let Some(found) = actual.certificates.iter().find(|c| c.proof == name) else {
        // a proof of that name that certifies no named dictionary is another one
        return Some(if actual.proofs.iter().any(|p| p == name) {
            Mismatch::Shape(name.to_owned())
        } else {
            Mismatch::Missing(name.to_owned())
        });
    };
    let exported = actual.find(Namespace::Value, from).map(|e| &e.entity);
    let about = exported.is_some_and(|e| e.module == found.module && e.name == found.value);
    (!about || !same(head, &found.head)).then(|| Mismatch::Shape(name.to_owned()))
}
