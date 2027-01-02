use super::*;

#[test]
fn lazy_builtin_lowering_matches_full_bundle() {
    let bundle = builtin_bundle_of(true);
    for (i, expected) in bundle.modules.iter().enumerate() {
        let lazy = builtin_module_of(&expected.name, true).expect("builtin exists");
        let mut normalized = expected.clone();
        normalized.each_span_mut(&mut |span| span.file = FileId::new(0));
        assert_eq!(
            lazy.source.name, bundle.sources[i].name,
            "source name mismatch for `{}`",
            expected.name
        );
        assert_eq!(
            lazy.source.text, bundle.sources[i].text,
            "source text mismatch for `{}`",
            expected.name
        );
        assert_eq!(
            lazy.module, normalized,
            "IR mismatch for lazy-lowered builtin `{}`",
            expected.name
        );
    }
    let full_decls = builtin_declarations();
    for (i, expected_decl) in full_decls.iter().enumerate() {
        let lazy = builtin_module_at(i, false).expect("builtin exists");
        assert_eq!(
            lazy.declarations.exports, expected_decl.exports,
            "exports mismatch for lazy-lowered builtin `{}`",
            expected_decl.module
        );
        assert_eq!(
            lazy.declarations.support_types, expected_decl.support_types,
            "support_types mismatch for lazy-lowered builtin `{}`",
            expected_decl.module
        );
        assert_eq!(
            lazy.declarations.local_schemes, expected_decl.local_schemes,
            "local_schemes mismatch for lazy-lowered builtin `{}`",
            expected_decl.module
        );
    }
    for (i, expected_alts) in bundle.alternatives.iter().enumerate() {
        let lazy = builtin_module_at(i, true).expect("builtin exists");
        let mut normalized = expected_alts.clone();
        for alt in &mut normalized {
            alt.each_span_mut(&mut |span| span.file = FileId::new(0));
        }
        assert_eq!(
            lazy.alternatives, normalized,
            "alternatives mismatch for lazy-lowered builtin `{}`",
            bundle.modules[i].name
        );
    }
}

/// The browser lowers the built-in modules one at a time as they are needed:
/// what the check of one leaves for a later one changes nothing.
#[test]
fn a_builtin_lowered_alone_is_the_same_in_any_order() {
    let lower = |idx| {
        types::check_one_for_lowering(idx, false, |module, typing, _| {
            ir::lower(module, typing).expect("built-in modules compile")
        })
        .expect("built-in index checked")
    };
    let forward: Vec<ir::Module> = (0..30).map(lower).collect();
    for (idx, expected) in forward.iter().enumerate().rev() {
        assert_eq!(&lower(idx), expected, "`{}`", expected.name);
    }
}
