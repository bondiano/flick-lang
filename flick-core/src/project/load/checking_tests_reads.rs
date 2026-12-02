/// Lowering reads the implementation while the consumer of the imported
/// signature can keep its checked and lowered module across the edit.
#[test]
fn body_edit_replaces_lowered_value_and_reuses_signature_reader() {
    const USE_VALUE: &str =
        "module A.Use exposing (result)\nimport A.Base exposing (value)\nresult : Int\nlet result = value\n";
    let mut cache = ModuleCache::default();
    cache.explain(true);
    let mut previous = None;
    for (value, reason) in [(1, "no earlier entry"), (2, "source"), (2, "reused")] {
        let base = format!("module A.Base exposing (value)\nvalue : Int\nlet value = {value}\n");
        let host = with_use(&base, USE_VALUE);
        let warm = said(&host, Mode::Compile, Some(&mut cache));
        assert_eq!(warm, said(&host, Mode::Compile, None));
        assert!(warm.0.is_empty(), "{:?}", warm.0);
        let provider = warm.1["A.Base"].1.as_ref().expect("lowered provider");
        let body = provider.items.iter().find_map(|item| match &item.kind {
            ir::ItemKind::Value { name, body, .. } if name == "value" => Some(&body.kind),
            _ => None,
        });
        assert_eq!(body, Some(&ir::ExprKind::Lit(ir::Lit::Int(value))));
        let reader = warm.1["A.Use"].1.as_ref().expect("lowered reader");
        let reader_reason = if let Some(kept) = previous.as_ref() {
            assert!(Arc::ptr_eq(kept, reader), "the importer retained its IR");
            "reused"
        } else {
            "no earlier entry"
        };
        assert_eq!(
            cache.reasons(),
            [("A.Base".into(), reason.into()), ("A.Use".into(), reader_reason.into())]
        );
        previous = Some(Arc::clone(reader));
    }
}
