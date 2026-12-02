/// Lowering reads the implementation while the consumer of the imported
/// signature can keep its checked and lowered module across the edit.
#[test]
fn body_edit_replaces_lowered_value_and_reuses_signature_reader() {
    const USE_VALUE: &str = "module A.Use exposing (result)\nimport A.Base exposing (value)\nresult : Int\nlet result = value\n";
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
            [
                ("A.Base".into(), reason.into()),
                ("A.Use".into(), reader_reason.into())
            ]
        );
        previous = Some(Arc::clone(reader));
    }
}

#[test]
fn signature_edit_rechecks_each_reader_and_reports_its_type_mismatch() {
    let readers = ["Left", "Right"];
    let roots = readers.map(|name| PathBuf::from(format!("/p/src/A/{name}.fl")));
    let mut host = Memory(BTreeMap::new());
    for (name, path) in readers.iter().zip(&roots) {
        host.0.insert(path.clone(), format!(
            "module A.{name} exposing (result)\nimport A.Base exposing (value)\nresult : Int\nlet result = value\n"
        ));
    }
    let mut cache = ModuleCache::default();
    cache.explain(true);
    for (ty, value, reused) in [
        ("Int", "1", false),
        ("Int", "1", true),
        ("String", "\"one\"", false),
        ("String", "\"one\"", true),
    ] {
        host.0.insert(
            "/p/src/A/Base.fl".into(),
            format!("module A.Base exposing (value)\nvalue : {ty}\nlet value = {value}\n"),
        );
        let warm = said_for(&host, &roots, Mode::Analyze, Some(&mut cache), 0, |_| {});
        let cold = said_for(&host, &roots, Mode::Analyze, None, 0, |_| {});
        assert_eq!(warm, cold);
        let reasons = cache.reasons();
        for name in readers {
            let module = format!("A.{name}");
            let reason = reasons.iter().find(|(m, _)| m == &module).expect("reader");
            assert_eq!(reason.1 == "reused", reused, "{reason:?}");
            if ty == "String" {
                assert!(
                    warm.0.iter().any(|d| d.starts_with("FLICK-T003 ")
                        && d.contains("Int")
                        && d.contains("String")
                        && d.contains(&format!("/{name}.fl:"))),
                    "{:?}",
                    warm.0
                );
            }
        }
        assert_eq!(warm.0.len(), if ty == "String" { 2 } else { 0 });
    }
}
