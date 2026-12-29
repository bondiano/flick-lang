//! Whole-program canonical `HashMap`, `Trie`, and `HashRing` promotion onto
//! the freestanding C99 persistent + transient collections runtime (`#2563`).

use flick_backend_support::specialize::SpecializedProgram;
use flick_ir::{IrType, Program, TypeRef};

use super::coll_promote::{NativeOp, promote_collection_module};
use super::target::TargetProfile;
use super::types::LlvmType;
use super::unboxed::UnboxedCatalog;

fn supported_hashmap_op(name: &str) -> Option<NativeOp> {
    let (foreign_mod, foreign_name, arity) = match name {
        "empty" => ("flick:rt", "hashMapEmpty", 0),
        "insert" => ("flick:rt", "hashMapInsert", 3),
        "remove" => ("flick:rt", "hashMapRemove", 2),
        "lookup" => ("flick:rt", "hashMapGet", 2),
        "has" => ("flick:rt", "hashMapHas", 2),
        "size" => ("flick:rt", "hashMapSize", 1),
        "is_empty" => ("flick:HashMap", "flickIsEmpty", 1),
        "modify" | "modify_pure" => ("flick:rt", "hashMapModify", 3),
        "reduce" | "reduce_pure" => ("flick:HashMap", "flickReduce", 3),
        "from_list" => ("flick:HashMap", "flickFromList", 2),
        "insert_many" => ("flick:HashMap", "flickSetMany", 2),
        "remove_many" => ("flick:HashMap", "flickRemoveMany", 2),
        _ => return None,
    };
    Some(NativeOp {
        foreign_mod,
        foreign_name,
        arity,
    })
}

fn supported_trie_op(name: &str) -> Option<NativeOp> {
    let (foreign_mod, foreign_name, arity) = match name {
        "empty" => ("flick:rt", "trieEmpty", 0),
        "insert" => ("flick:rt", "trieInsert", 3),
        "remove" => ("flick:rt", "trieRemove", 2),
        "remove_many" => ("flick:rt", "trieRemoveMany", 2),
        "get" => ("flick:rt", "trieGet", 2),
        "has" => ("flick:rt", "trieHas", 2),
        "size" => ("flick:rt", "trieSize", 1),
        "is_empty" => ("flick:rt", "trieIsEmpty", 1),
        "keys_with_prefix" => ("flick:rt", "trieKeysWithPrefix", 2),
        "longest_prefix_of" => ("flick:rt", "trieLongestPrefixOf", 2),
        "modify" | "modify_pure" => ("flick:rt", "trieModify", 3),
        "reduce" | "reduce_pure" => ("flick:rt", "trieReduce", 3),
        "map" | "map_pure" => ("flick:rt", "trieMap", 2),
        "filter" | "filter_pure" => ("flick:rt", "trieFilter", 2),
        _ => return None,
    };
    Some(NativeOp {
        foreign_mod,
        foreign_name,
        arity,
    })
}

fn supported_hashring_op(name: &str) -> Option<NativeOp> {
    let (foreign_mod, foreign_name, arity) = match name {
        "make" => ("flick:rt", "hashRingMake", 2),
        "add" => ("flick:rt", "hashRingAdd", 3),
        "remove" => ("flick:rt", "hashRingRemove", 2),
        "has" => ("flick:rt", "hashRingHas", 2),
        "get" => ("flick:rt", "hashRingGet", 2),
        "get_shards" => ("flick:rt", "hashRingGetShards", 2),
        _ => return None,
    };
    Some(NativeOp {
        foreign_mod,
        foreign_name,
        arity,
    })
}

/// Promotes canonical primitive, string, and structural-aggregate key `HashMap`
/// uses across `specialized` into native `flick:rt` / `flick:HashMap` HAMT calls.
pub(super) fn promote_canonical_hashmaps(
    program: &Program,
    profile: TargetProfile,
    specialized: &mut SpecializedProgram,
) -> bool {
    let mut catalog = UnboxedCatalog::build(program, profile);
    promote_collection_module(
        specialized,
        "HashMap",
        Some("HashMap.Trie"),
        supported_hashmap_op,
        |ty| is_canonical_hamt_type(ty, program, &mut catalog),
    )
}

/// Promotes `Trie` uses across `specialized` into C99 TST calls.
pub(super) fn promote_tries(specialized: &mut SpecializedProgram) -> bool {
    promote_collection_module(
        specialized,
        "Trie",
        Some("Trie.Node"),
        supported_trie_op,
        |_| true,
    )
}

/// Promotes `HashRing` uses across `specialized` into C99 consistent-ring calls.
pub(super) fn promote_hashrings(specialized: &mut SpecializedProgram) -> bool {
    promote_collection_module(specialized, "HashRing", None, supported_hashring_op, |_| {
        true
    })
}

fn is_canonical_hamt_type(ty: &TypeRef, program: &Program, catalog: &mut UnboxedCatalog) -> bool {
    match &**ty {
        IrType::Named { module, name, args } => {
            if module == "HashMap" && name == "HashMap" {
                if args.len() != 3 {
                    return false;
                }
                let witness_ok = matches!(
                    &*args[0],
                    IrType::Named {
                        module: wm,
                        name: wn,
                        args: wargs
                    } if wm == "EqHash" && wn == "Canonical" && wargs.is_empty()
                );
                let key_ok = is_supported_hamt_key(&args[1], program, catalog);
                return witness_ok && key_ok;
            }
            args.iter()
                .all(|a| is_canonical_hamt_type(a, program, catalog))
        }
        IrType::Tuple(elems) => elems
            .iter()
            .all(|e| is_canonical_hamt_type(e, program, catalog)),
        IrType::Fun { param, result, .. } => {
            is_canonical_hamt_type(param, program, catalog)
                && is_canonical_hamt_type(result, program, catalog)
        }
        IrType::Record { fields, .. } => fields
            .iter()
            .all(|(_, f)| is_canonical_hamt_type(f, program, catalog)),
        IrType::Forall { body, .. } => is_canonical_hamt_type(body, program, catalog),
        _ => true,
    }
}

fn is_supported_hamt_key(ty: &TypeRef, program: &Program, catalog: &mut UnboxedCatalog) -> bool {
    if is_primitive_or_string_key(ty) {
        return true;
    }
    if !is_structural_key_shape(ty) {
        return false;
    }
    matches!(catalog.resolve_type(program, ty), LlvmType::Agg(_))
}

fn is_structural_key_shape(ty: &TypeRef) -> bool {
    if is_primitive_or_string_key(ty) {
        return true;
    }
    match &**ty {
        IrType::Tuple(elems) => !elems.is_empty() && elems.iter().all(is_structural_key_shape),
        IrType::Named { module, name, args }
            if matches!(
                (module.as_str(), name.as_str()),
                ("Prelude" | "Core" | "Option", "Option")
                    | ("Prelude" | "Core" | "Result", "Result")
            ) =>
        {
            args.iter().all(is_structural_key_shape)
        }
        IrType::Record { fields, tail: None } => {
            fields.iter().all(|(_, f)| is_structural_key_shape(f))
        }
        _ => false,
    }
}

fn is_primitive_or_string_key(ty: &TypeRef) -> bool {
    let IrType::Named { module, name, args } = &**ty else {
        return false;
    };
    if !args.is_empty() {
        return false;
    }
    matches!(
        (module.as_str(), name.as_str()),
        (
            "Prelude" | "Int" | "Bool" | "Float" | "String",
            "Int" | "Bool" | "Float" | "String" | "Unit"
        ) | (
            "Int8"
                | "Int16"
                | "Int32"
                | "Int64"
                | "UInt8"
                | "UInt16"
                | "UInt32"
                | "UInt64"
                | "Float32",
            "Int8"
                | "Int16"
                | "Int32"
                | "Int64"
                | "UInt8"
                | "UInt16"
                | "UInt32"
                | "UInt64"
                | "Float32"
        )
    )
}
