#[test]
fn an_unchanged_package_interface_serves_its_importers_across_edits() {
    let mut cache = ModuleCache::default();
    cache.explain(true);
    for items in ["1", "1, 2"] {
        let base = format!(
            "module A.Base exposing (x)\nimport List exposing (..)\nx : Int\nlet x = length [{items}]\n"
        );
        let host = with_use(
            &base,
            "module A.Use exposing (y)\nimport A.Base exposing (x)\nimport List exposing (..)\ny : Int\nlet y = length [x]\n",
        );
        let (_, diagnostics) = analyzed(&host, Some(&mut cache));
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        for reader in ["Base", "Use"] {
            let read = cache.interfaces_read(&format!("/p/src/A/{reader}.fl"));
            assert!(read.contains(&"List".to_owned()), "{read:?}");
        }
    }
    let checked = cache.reasons();
    assert!(checked.contains(&("A.Use".into(), "reused".into())), "{checked:?}");
}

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
            assert!(reader.ptr_eq(kept), "the importer retained its IR");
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
        previous = Some(reader.clone());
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

#[test]
fn adding_a_visible_instance_replaces_the_missing_dictionary() {
    const CLASS: &str = "module A.Base exposing (Sized(..))\nclass Sized a =\n  size : a -> Int\n";
    const INSTANCE: &str = "instance Sized Int =\n  let size n = n\n";
    const READER: &str = "module A.Use exposing (result)\nimport A.Base exposing (Sized(..))\nresult : Int\nlet result = size (3 : Int)\n";
    let mut cache = ModuleCache::default();
    let mut previous = None;
    for (count, expect_reuse) in [(0, false), (0, true), (1, false), (1, true), (2, false)] {
        let host = with_use(&format!("{CLASS}{}", INSTANCE.repeat(count)), READER);
        let (warm, diagnostics) = analyzed(&host, Some(&mut cache));
        let (cold, expected) = analyzed(&host, None);
        assert_eq!(diagnostics, expected);
        let reader = &warm["A.Use"];
        assert_eq!(reader.dicts, cold["A.Use"].dicts);
        match count {
            0 => assert!(
                diagnostics
                    .iter()
                    .any(|d| d.contains("Sized") && d.contains("Int")),
                "{diagnostics:?}"
            ),
            1 => {
                assert!(diagnostics.is_empty(), "{diagnostics:?}");
                let start = u32::try_from(READER.rfind("size").expect("method site"))
                    .expect("small fixture");
                let evidence = &reader.dicts[&(start, start + 4)];
                assert!(
                    matches!(evidence.as_slice(), [types::Dict::Instance {module, name, args}]
                    if module == "A.Base" && name.contains("Sized") && args.is_empty()),
                    "{evidence:?}"
                );
            }
            2 => assert!(
                diagnostics
                    .iter()
                    .any(|d| d.contains("overlap") || d.contains("duplicate")),
                "{diagnostics:?}"
            ),
            _ => unreachable!(),
        }
        if let Some(kept) = previous.as_ref()
            && count != 2
        {
            assert_eq!(Arc::ptr_eq(kept, reader), expect_reuse);
        }
        previous = Some(reader.clone());
    }
}

#[test]
fn negative_lookup_survives_an_unrelated_scope_and_tracks_appearance_and_removal() {
    const READER: &str = "module A.Use exposing (result)\nimport A.Base\nresult : Int\nlet result = A.Base.missing\n";
    const ABSENT: &str = "module A.Base exposing (value)\nvalue : Int\nlet value = 1\n";
    const PRESENT: &str = "module A.Base exposing (missing)\nmissing : Int\nlet missing = 2\n";
    let roots = ["/p/src/A/Use.fl", "/p/src/A/Other.fl"].map(PathBuf::from);
    let mut cache = ModuleCache::default();
    cache.explain(true);
    for (provider, unrelated, reason) in [
        (ABSENT, 1, "no earlier entry"),
        (ABSENT, 1, "reused"),
        (ABSENT, 2, "reused"),
        (PRESENT, 2, "import A.Base ← source"),
        (PRESENT, 2, "reused"),
        (ABSENT, 2, "import A.Base ← source"),
    ] {
        let mut host = with_use(provider, READER);
        host.0.insert(
            roots[1].clone(),
            format!(
                "module A.Other exposing (missing)\nmissing : Int\nlet missing = {unrelated}\n"
            ),
        );
        let warm = said_for(&host, &roots, Mode::Analyze, Some(&mut cache), 0, |_| {});
        assert_eq!(
            warm,
            said_for(&host, &roots, Mode::Analyze, None, 0, |_| {})
        );
        assert!(cache.reasons().contains(&("A.Use".into(), reason.into())));
        if provider == PRESENT {
            assert!(warm.0.is_empty(), "{:?}", warm.0);
        } else {
            assert_eq!(warm.0.len(), 1, "{:?}", warm.0);
            let error = &warm.0[0];
            assert!(
                error.starts_with("FLICK-R004 ")
                    && error.contains("missing")
                    && error.contains("Use.fl:"),
                "{error}"
            );
        }
    }
}

#[test]
fn a_value_reader_ignores_another_exports_scheme_in_memory_and_in_the_store() {
    const READ: &str = "module A.Use exposing (result)\nimport A.Base exposing (read)\nresult : Int\nlet result = read\n";
    let mut cache = ModuleCache::default();
    cache.explain(true);
    #[cfg(feature = "native-project")]
    let saved = Saved::default();
    for (other_type, other_value, hit) in [("Int", "1", false), ("String", "\"one\"", true)] {
        let base = format!(
            "module A.Base exposing (read, spare)\nread : Int\nlet read = 9\nspare : {other_type}\nlet spare = {other_value}\n"
        );
        let host = with_use(&base, READ);
        let clean = said(&host, Mode::Compile, None);
        assert!(clean.0.is_empty(), "{:?}", clean.0);
        assert_eq!(said(&host, Mode::Compile, Some(&mut cache)), clean);
        let reused = cache.reasons().contains(&("A.Use".into(), "reused".into()));
        assert_eq!(reused, hit, "{:?}", cache.reasons());
        #[cfg(feature = "native-project")]
        {
            let mut store = ModuleCache::of_process("T06", &saved);
            assert_eq!(said(&host, Mode::Compile, Some(&mut store)), clean);
            assert_eq!(
                store
                    .reasons()
                    .contains(&("A.Use".into(), "taken from the store".into())),
                hit,
                "{:?}",
                store.reasons()
            );
        }
    }
}

#[cfg(feature = "native-project")]
#[test]
fn stored_reads_follow_the_current_import_branch_after_a_file_is_removed() {
    // Panic if validation even tries to read the old branch, including a
    // file-system miss that would otherwise be hidden by a later rebuild.
    struct BranchHost {
        files: Memory,
        forbidden: Option<PathBuf>,
    }
    impl Host for BranchHost {
        fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
            assert_ne!(self.forbidden.as_deref(), Some(path), "obsolete file read");
            self.files.read(path)
        }

        fn display(&self, path: &Path) -> String {
            self.files.display(path)
        }
    }

    let saved = Saved::default();
    let roots = [PathBuf::from("/p/src/Use.fl")];
    for (selected, value, restored) in [("A", 1, false), ("B", 2, false), ("B", 2, true)] {
        let host = BranchHost {
            files: Memory(BTreeMap::from([
                (
                    roots[0].clone(),
                    format!(
                        "module Use exposing (result)\nimport {selected} exposing (value)\nresult : Int\nlet result = value\n"
                    ),
                ),
                (
                    format!("/p/src/{selected}.fl").into(),
                    format!(
                        "module {selected} exposing (value)\nvalue : Int\nlet value = {value}\n"
                    ),
                ),
            ])),
            forbidden: (selected == "B").then(|| "/p/src/A.fl".into()),
        };
        let mut sources = SourceMap::default();
        let project = library(&mut sources);
        let mut cache = ModuleCache::of_process("T27", &saved);
        let warm = run(
            &host,
            &mut sources,
            Some(&project),
            &roots,
            Mode::Compile,
            Some(&mut cache),
            None,
        );
        assert!(warm.diagnostics.is_empty(), "{:?}", warm.diagnostics);
        assert_eq!(
            cache
                .reasons()
                .contains(&("Use".into(), "taken from the store".into())),
            restored
        );
        let modules = cache.interfaces_read("/p/src/Use.fl");
        assert!(modules.contains(&selected.to_owned()), "{modules:?}");
        let inactive = if selected == "A" { "B" } else { "A" };
        assert!(!modules.contains(&inactive.to_owned()), "{modules:?}");
    }
}

/// A proof in a module inside another one reads the code of a third as any
/// proof does.
#[test]
fn a_proof_of_an_inline_module_follows_the_code_it_unfolds() {
    const PROOF: &str = "module A.Use\nimport A.Base exposing (truth)\nmodule Laws =\n  proof returns_true where equal (truth true) true = refl\n";
    let roots = [PathBuf::from("/p/src/A/Use.fl")];
    let mut cache = ModuleCache::default();
    for (parameter, body, proves) in [("v", "v", true), ("_", "false", false), ("v", "v", true)] {
        let base = format!(
            "module A.Base exposing (truth)\ntruth : Bool -> Bool\nlet truth {parameter} = {body}\n"
        );
        let host = with_use(&base, PROOF);
        let clean = said_for(&host, &roots, Mode::Compile, None, 0, |_| {});
        let warm = said_for(&host, &roots, Mode::Compile, Some(&mut cache), 0, |_| {});
        assert_eq!(clean.0.is_empty(), proves, "{:?}", clean.0);
        assert_eq!(warm, clean);
    }
}

#[test]
fn unfolded_body_edit_invalidates_only_proofs_that_read_it() {
    const PROOF: &str = "module A.Use\nimport A.Base exposing (truth)\nproof returns_true where equal (truth true) true = refl\n";
    const INDEPENDENT: &str =
        "module A.Independent\nproof reflexive (x : Bool) where equal x x = refl\n";
    const SIGNATURE: &str = "module A.Signature exposing (apply_truth)\nimport A.Base exposing (truth)\napply_truth : Bool -> Bool\nlet apply_truth v = truth v\n";
    let roots = [
        "/p/src/A/Use.fl",
        "/p/src/A/Independent.fl",
        "/p/src/A/Signature.fl",
    ]
    .map(PathBuf::from);
    let mut cache = ModuleCache::default();
    cache.explain(true);
    for (body, spare, repeat, should_prove) in [
        ("v", 1, false, true),
        ("v", 1, true, true),
        ("v", 2, true, true),
        ("false", 2, false, false),
        ("v", 2, false, true),
    ] {
        let parameter = if should_prove { "v" } else { "_" };
        let base = format!(
            "module A.Base exposing (truth, spare)\ntruth : Bool -> Bool\nlet truth {parameter} = {body}\nspare : Int\nlet spare = {spare}\n"
        );
        let mut host = with_use(&base, PROOF);
        host.0.insert(roots[1].clone(), INDEPENDENT.to_owned());
        host.0.insert(roots[2].clone(), SIGNATURE.to_owned());
        let warm = said_for(&host, &roots, Mode::Compile, Some(&mut cache), 0, |_| {});
        let clean = said_for(&host, &roots, Mode::Compile, None, 0, |_| {});
        assert_eq!(warm, clean);
        if should_prove {
            assert!(warm.0.is_empty(), "{:?}", warm.0);
        } else {
            assert!(
                warm.0
                    .iter()
                    .any(|d| d.starts_with("FLICK-T080 `returns_true` is false")
                        && d.contains("Use.fl:")),
                "{:?}",
                warm.0
            );
        }
        let reasons = cache.reasons();
        if repeat {
            assert!(
                reasons.contains(&("A.Use".into(), "reused".into())),
                "{reasons:?}"
            );
        }
        if !should_prove {
            assert!(
                reasons.contains(&("A.Signature".into(), "reused".into())),
                "{reasons:?}"
            );
            assert!(
                reasons.contains(&("A.Independent".into(), "reused".into())),
                "{reasons:?}"
            );
            assert!(
                reasons.iter().any(|(m, r)| m == "A.Use" && r != "reused"),
                "{reasons:?}"
            );
        }
    }
}

/// A module that applies a lemma replays its derivation, so it is checked
/// again; one that only calls a function beside the proof is not.
#[test]
fn another_derivation_of_a_lemma_is_read_by_those_that_apply_it() {
    const LEMMA_USER: &str = "module A.Use\nimport A.Base as Base\nproof back (x : Bool) where equal x (Base.same x) = symm (Base.same_is x)\n";
    const CALLER: &str = "module A.Caller exposing (result)\nimport A.Base exposing (same)\nresult : Bool\nlet result = same true\n";
    let roots = ["/p/src/A/Use.fl", "/p/src/A/Caller.fl"].map(PathBuf::from);
    let mut cache = ModuleCache::default();
    cache.explain(true);
    for (at, (statement, derivation, fails)) in [
        ("equal (same x) x", "refl", false),
        ("equal (same x) x", "trans x refl refl", false),
        // the same value, but no longer what the lemma is applied for
        ("equal x x", "refl", true),
        ("equal (same x) x", "trans false refl refl", true),
        ("equal (same x) x", "symm refl", false),
    ]
    .into_iter()
    .enumerate()
    {
        let base = format!(
            "module A.Base exposing (..)\nsame : Bool -> Bool\nlet same x = x\nproof same_is (x : Bool) where {statement} = {derivation}\n"
        );
        let mut host = with_use(&base, LEMMA_USER);
        host.0.insert(roots[1].clone(), CALLER.to_owned());
        let warm = said_for(&host, &roots, Mode::Compile, Some(&mut cache), 0, |_| {});
        let clean = said_for(&host, &roots, Mode::Compile, None, 0, |_| {});
        assert_eq!(warm, clean);
        assert_eq!(!warm.0.is_empty(), fails, "{derivation}: {:?}", warm.0);
        let reasons = cache.reasons();
        let reused = |module: &str| reasons.contains(&(module.into(), "reused".into()));
        assert_eq!((reused("A.Use"), reused("A.Caller")), (false, at > 0), "{reasons:?}");
    }
}

#[test]
fn imported_implicit_conversion_tracks_its_inner_dictionary() {
    const BASE: &str = "module A.Base exposing (Box(..), A(..), B(..), Convert(..))\n\
        type Box a = Box a\ntype A = A\ntype B = B\n\
        class Convert a b =\n  convert : a -> b\n\
        @implicit\ninstance Convert a b => Convert (Box a) (Box b) =\n  let convert (Box x) = Box (convert x)\n";
    const LEAF: &str = "instance Convert A B =\n  let convert _ = B\n";
    const READER: &str = "module A.Use exposing (result)\nimport A.Base exposing (..)\n\
        result : Box B\nlet result = Box A\n";
    let mut cache = ModuleCache::default();
    for leaf in ["", LEAF, LEAF, ""] {
        let host = with_use(&format!("{BASE}{leaf}"), READER);
        let (warm, diagnostics) = analyzed(&host, Some(&mut cache));
        let (cold, expected) = analyzed(&host, None);
        assert_eq!(diagnostics, expected);
        for reader in [&warm["A.Use"], &cold["A.Use"]] {
            if leaf.is_empty() {
                assert!(reader.coercions.is_empty());
                assert!(
                    matches!(diagnostics.as_slice(), [d] if d.starts_with("FLICK-T003 ")),
                    "{diagnostics:?}"
                );
            } else {
                assert!(diagnostics.is_empty(), "{diagnostics:?}");
                let mut conversions = reader.coercions.values();
                let conversion = conversions.next().expect("implicit call");
                assert!(conversions.next().is_none());
                assert_eq!(conversion.method, "convert");
                assert!(
                    matches!(&conversion.dict, types::Dict::Instance { module, args, .. }
                    if module == "A.Base" && matches!(args.as_slice(), [types::Dict::Instance { module, name, args }]
                        if module == "A.Base" && name == "Convert A B" && args.is_empty()))
                );
            }
        }
    }
}
