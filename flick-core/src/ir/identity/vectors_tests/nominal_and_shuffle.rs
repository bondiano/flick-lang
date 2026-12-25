//! Golden nominal & generative module-application vectors plus cross-axis shuffle tests
//! (map insertion order, interner order, source/checkout paths, module/declaration/local-ID order).

use std::collections::{BTreeMap, HashMap};
use std::io;
use std::path::{Path, PathBuf};

use flick_ir::{Expr, ExprKind, FileId, IrType, Item, ItemKind, Lit, Span, TypeInterner};

use super::{CorpusVector, assert_cbor_round_trip, load_corpus, vectors_by_id};
use crate::diagnostics::Severity;
use crate::iface::{Export, Namespace};
use crate::ir::identity::vectors::{hex, unhex};
use crate::ir::identity::{
    BodyHash, CborValue, CodeGraphNode, CodeMemberId, DecodeLimits, DefId, LocalCodeDigest, TypeId,
    canonical_body, close_modules, condense_code_graph, encode_canonical, provenance_from_origins,
};
use crate::ir::tests::lower_text;
use crate::project::{Compilation, Host, Project, compile, discover};
use crate::source::SourceMap;

struct MemoryHost {
    root: PathBuf,
    files: BTreeMap<PathBuf, String>,
}

impl MemoryHost {
    fn new(root: &Path, entries: &[(&str, &str)]) -> Self {
        let files = entries
            .iter()
            .map(|(rel, content)| {
                let mut path = root.to_path_buf();
                for seg in rel.split('/') {
                    path.push(seg);
                }
                (path, (*content).to_owned())
            })
            .collect();
        Self {
            root: root.to_path_buf(),
            files,
        }
    }
}

impl Host for MemoryHost {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        self.files
            .get(path)
            .map(|text| text.as_bytes().to_vec())
            .ok_or_else(|| io::ErrorKind::NotFound.into())
    }

    fn display(&self, path: &Path) -> String {
        path.strip_prefix(&self.root)
            .unwrap_or(path)
            .display()
            .to_string()
    }
}

fn platform_root(subpath: &str) -> PathBuf {
    #[cfg(windows)]
    let mut path = PathBuf::from(r"C:\");
    #[cfg(not(windows))]
    let mut path = PathBuf::from("/");
    for segment in subpath.split('/').filter(|s| !s.is_empty()) {
        path.push(segment);
    }
    path
}

fn compile_memory_project(
    root: &Path,
    files: &[(&str, &str)],
    entry_paths: &[&str],
) -> (Project, Compilation) {
    let host = MemoryHost::new(root, files);
    let mut sources = SourceMap::default();
    let project = discover(&host, &mut sources, root, None)
        .expect("valid flick.toml")
        .expect("project discovered");
    let roots: Vec<PathBuf> = entry_paths
        .iter()
        .map(|rel| {
            let mut p = root.to_path_buf();
            for seg in rel.split('/') {
                p.push(seg);
            }
            p
        })
        .collect();
    let (diagnostics, compilation) = compile(&host, &mut sources, Some(&project), &roots);
    let errors: Vec<_> = diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(errors.is_empty(), "unexpected compile errors: {errors:#?}");
    (project, compilation)
}

fn find_export<'a>(
    compilation: &'a Compilation,
    module_name: &str,
    namespace: Namespace,
    name: &str,
) -> &'a Export {
    compilation
        .modules
        .iter()
        .find(|m| m.name == module_name)
        .unwrap_or_else(|| panic!("missing module `{module_name}`"))
        .interface
        .find(namespace, name)
        .unwrap_or_else(|| panic!("missing export `{module_name}.{name}`"))
}

fn manifest(pkg: &str) -> String {
    format!(
        "schema-version = 1\n\
         [project]\nkind = \"lib\"\n\
         [package]\nname = \"{pkg}\"\nversion = \"0.1.0\"\n"
    )
}

fn assert_def_id_vector(vec: &CorpusVector, def_id: &DefId) {
    let bytes = def_id.to_cbor_bytes();
    assert_cbor_round_trip(&bytes, &vec.id);
    assert_eq!(hex(&bytes), vec.cbor_hex, "{}: DefId CBOR", vec.id);
    assert_eq!(
        hex(&def_id.digest()),
        vec.digest_hex,
        "{}: DefId digest",
        vec.id
    );
    assert_eq!(
        DefId::from_cbor_bytes(&bytes, DecodeLimits::DEFAULT),
        Ok(def_id.clone())
    );
    if let Some(qname) = vec.query_name.as_deref() {
        let qk = def_id.query_key(qname);
        assert_eq!(
            hex(qk.as_bytes()),
            vec.query_key_digest_hex.as_deref().expect("qk digest"),
            "{}: QueryKey digest",
            vec.id
        );
        assert_eq!(
            hex(&qk.to_wire()),
            vec.query_key_wire_hex.as_deref().expect("qk wire"),
            "{}: QueryKey wire",
            vec.id
        );
    }
}

fn assert_type_id_vector(vec: &CorpusVector, type_id: &TypeId) {
    let bytes = type_id.to_cbor_bytes();
    assert_cbor_round_trip(&bytes, &vec.id);
    assert_eq!(hex(&bytes), vec.cbor_hex, "{}: TypeId CBOR", vec.id);
    assert_eq!(
        hex(&type_id.digest()),
        vec.digest_hex,
        "{}: TypeId digest",
        vec.id
    );
    assert_eq!(
        TypeId::from_cbor_bytes(&bytes, DecodeLimits::DEFAULT),
        Ok(type_id.clone())
    );
    let th = type_id.type_hash();
    assert_eq!(
        hex(th.as_bytes()),
        vec.type_hash_digest_hex
            .as_deref()
            .expect("type_hash digest"),
        "{}: TypeHash digest",
        vec.id
    );
    assert_eq!(
        hex(&th.to_wire()),
        vec.type_hash_wire_hex.as_deref().expect("type_hash wire"),
        "{}: TypeHash wire",
        vec.id
    );
    if let Some(qname) = vec.query_name.as_deref() {
        let qk = type_id.query_key(qname);
        assert_eq!(
            hex(qk.as_bytes()),
            vec.query_key_digest_hex.as_deref().expect("qk digest"),
            "{}: QueryKey digest",
            vec.id
        );
        assert_eq!(
            hex(&qk.to_wire()),
            vec.query_key_wire_hex.as_deref().expect("qk wire"),
            "{}: QueryKey wire",
            vec.id
        );
    }
}

#[test]
fn golden_nominal_wrappers_match_across_relocation() {
    let corpus = load_corpus();
    let by_id = vectors_by_id(&corpus);
    let ids_manifest = manifest("acme/ids");
    let ids_src = "\
module App.Ids exposing (UserId, OrderId, UserTag, OrderTag, PlainInt)
opaque type alias UserId = Int
opaque type alias OrderId = Int
type UserTag = UserTag Int
type OrderTag = OrderTag Int
type alias PlainInt = Int
";
    for root in [
        platform_root("checkout-alpha/ids"),
        platform_root("var/ci/deep/checkout-beta/ids"),
    ] {
        let (project, comp) = compile_memory_project(
            &root,
            &[("flick.toml", &ids_manifest), ("src/App/Ids.fl", ids_src)],
            &["src/App/Ids.fl"],
        );
        let provenance = comp
            .module_provenance_for_project(&project, None)
            .expect("provenance");
        for (name, vec_id) in [
            ("UserId", "nominal.opaque_user_id"),
            ("OrderId", "nominal.opaque_order_id"),
            ("UserTag", "nominal.adt_user_tag"),
            ("OrderTag", "nominal.adt_order_tag"),
        ] {
            let tid = TypeId::from_export(
                find_export(&comp, "App.Ids", Namespace::Type, name),
                &provenance,
            )
            .expect("nominal TypeId");
            assert_type_id_vector(by_id[vec_id], &tid);
        }
        let plain_def = DefId::from_export(
            find_export(&comp, "App.Ids", Namespace::Type, "PlainInt"),
            &provenance,
        )
        .expect("PlainInt DefId");
        assert!(TypeId::from_definition(plain_def.clone()).is_none());
        assert_def_id_vector(by_id["nominal.transparent_alias_def"], &plain_def);
    }
}

#[test]
fn golden_generative_token_applications_match_across_relocation_and_order() {
    let corpus = load_corpus();
    let by_id = vectors_by_id(&corpus);

    let tok_manifest = manifest("acme/tokens");
    let tok_files = [
        ("flick.toml", tok_manifest.as_str()),
        (
            "src/App/Contracts.fl",
            "module App.Contracts exposing (Source)\ntype module Source =\n  seed : String\n",
        ),
        (
            "src/App/Argument.fl",
            "module App.Argument exposing (seed)\nseed : String\nlet seed = \"Ada\"\n",
        ),
        (
            "src/App/Make.fl",
            "module App.Make(S : App.Contracts.Source) : Result\n\
             type Token = Token String\n\
             value : Token\nlet value = Token S.seed\n\
             type module Result =\n  type Token\n  value : Token\n",
        ),
        (
            "src/App/Instances.fl",
            "module App.Instances exposing (SiteA, SiteB)\n\
             module SiteA = App.Make(App.Argument)\n\
             module SiteB = App.Make(App.Argument)\n",
        ),
        (
            "src/App/Facade.fl",
            "module App.Facade exposing (Token, value)\n\
             import App.Instances.SiteA exposing (Token, value)\n",
        ),
    ];
    for (root, entries) in [
        (
            platform_root("workspace-one/tokens"),
            &["src/App/Instances.fl", "src/App/Facade.fl"][..],
        ),
        (
            platform_root("nested/mirror-two/tokens"),
            &["src/App/Facade.fl", "src/App/Instances.fl"][..],
        ),
    ] {
        let (project, comp) = compile_memory_project(&root, &tok_files, entries);
        let provenance = comp
            .module_provenance_for_project(&project, None)
            .expect("provenance");
        let site_a = TypeId::from_export(
            find_export(&comp, "App.Instances.SiteA", Namespace::Type, "Token"),
            &provenance,
        )
        .expect("SiteA.Token");
        let site_b = TypeId::from_export(
            find_export(&comp, "App.Instances.SiteB", Namespace::Type, "Token"),
            &provenance,
        )
        .expect("SiteB.Token");
        let facade = TypeId::from_export(
            find_export(&comp, "App.Facade", Namespace::Type, "Token"),
            &provenance,
        )
        .expect("Facade.Token");

        assert_type_id_vector(by_id["nominal.gen_site_a_token"], &site_a);
        assert_type_id_vector(by_id["nominal.gen_site_b_token"], &site_b);
        assert_eq!(facade, site_a, "Facade must preserve SiteA defining TypeId");
        assert_ne!(site_a, site_b);
    }
}

#[test]
fn golden_generative_store_applications_distinguish_sites() {
    let corpus = load_corpus();
    let by_id = vectors_by_id(&corpus);

    let store_manifest = manifest("acme/stores");
    let store_files = [
        ("flick.toml", store_manifest.as_str()),
        (
            "src/App/StoreContracts.fl",
            "module App.StoreContracts exposing (StoreConfig, StoreRole)\n\
             type module StoreConfig =\n  prefix : String\n\
             type module StoreRole =\n  service Store =\n    get : String ->{} Option String\n",
        ),
        (
            "src/App/PrimaryConfig.fl",
            "module App.PrimaryConfig exposing (prefix)\nprefix : String\nlet prefix = \"primary\"\n",
        ),
        (
            "src/App/ReplicaConfig.fl",
            "module App.ReplicaConfig exposing (prefix)\nprefix : String\nlet prefix = \"replica\"\n",
        ),
        (
            "src/App/MakeStore.fl",
            "module App.MakeStore(C : App.StoreContracts.StoreConfig) : App.StoreContracts.StoreRole\n\
             service Store =\n  get : String ->{} Option String\n",
        ),
        (
            "src/App/Stores.fl",
            "module App.Stores exposing (Primary, Replica)\n\
             module Primary = App.MakeStore(App.PrimaryConfig)\n\
             module Replica = App.MakeStore(App.ReplicaConfig)\n",
        ),
    ];
    let (project, comp) = compile_memory_project(
        &platform_root("workspace-stores"),
        &store_files,
        &["src/App/Stores.fl"],
    );
    let provenance = comp
        .module_provenance_for_project(&project, None)
        .expect("provenance");
    let primary = TypeId::from_export(
        find_export(&comp, "App.Stores.Primary", Namespace::Type, "Store"),
        &provenance,
    )
    .expect("Primary.Store");
    let replica = TypeId::from_export(
        find_export(&comp, "App.Stores.Replica", Namespace::Type, "Store"),
        &provenance,
    )
    .expect("Replica.Store");
    assert_type_id_vector(by_id["nominal.gen_primary_store"], &primary);
    assert_type_id_vector(by_id["nominal.gen_replica_store"], &replica);
    assert_ne!(primary, replica);
}

#[test]
fn shuffle_cbor_map_insertion_order_preserves_canonical_bytes() {
    let corpus = load_corpus();
    let by_id = vectors_by_id(&corpus);

    let pairs = [
        (CborValue::from(10_u32), CborValue::from(1_u32)),
        (CborValue::from(100_u32), CborValue::from(2_u32)),
        (CborValue::from(-1_i32), CborValue::from(3_u32)),
        (CborValue::from("z"), CborValue::from(4_u32)),
        (CborValue::from("aa"), CborValue::from(5_u32)),
        (
            CborValue::Array(vec![CborValue::from(100_u32)]),
            CborValue::from(6_u32),
        ),
        (
            CborValue::Array(vec![CborValue::from(-1_i32)]),
            CborValue::from(7_u32),
        ),
        (CborValue::Bool(false), CborValue::from(8_u32)),
    ];
    for shift in 0..pairs.len() {
        let mut rotated = pairs.to_vec();
        rotated.rotate_left(shift);
        for candidate in [rotated.clone(), rotated.into_iter().rev().collect()] {
            let map = CborValue::try_map(candidate).expect("unique keys");
            let bytes = encode_canonical(&map);
            assert_eq!(hex(&bytes), by_id["cbor.map_rfc8949"].cbor_hex);
            assert_eq!(
                blake3::hash(&bytes).to_hex().as_str(),
                by_id["cbor.map_rfc8949"].digest_hex
            );
        }
    }
}

#[test]
fn shuffle_interner_origins_and_local_binders_preserve_canonical_bytes() {
    let corpus = load_corpus();
    let by_id = vectors_by_id(&corpus);

    let build_interned_body = |distractor_order: &[&str], origin_order: &[(&str, &str)]| {
        let mut interner = TypeInterner::new();
        for &name in distractor_order {
            let _ = interner.intern(IrType::Named {
                module: "Noise".into(),
                name: name.into(),
                args: vec![],
            });
        }
        let int_ty = interner.intern(IrType::Named {
            module: "Prelude".into(),
            name: "Int".into(),
            args: vec![],
        });
        let span = Span::new(FileId::new(0), 0, 0);
        let item = Item {
            kind: ItemKind::Value {
                name: "answer".into(),
                type_params: vec![],
                dicts: vec![],
                dict_constraints: vec![],
                ty: Some(int_ty.clone()),
                inline: None,
                optimize: None,
                body: Expr {
                    kind: ExprKind::Lit(Lit::Int(7)),
                    ty: Some(int_ty),
                    span,
                },
            },
            span,
        };
        let origins: BTreeMap<String, String> = origin_order
            .iter()
            .map(|&(m, o)| (m.to_owned(), o.to_owned()))
            .collect();
        canonical_body(&item, &origins).expect("canonical body")
    };
    let forward = build_interned_body(
        &["A", "B", "C", "D"],
        &[("Prelude", "std"), ("Extra", "workspace:extra")],
    );
    let reversed = build_interned_body(
        &["D", "C", "B", "A"],
        &[("Extra", "workspace:extra"), ("Prelude", "std")],
    );
    let scrambled = build_interned_body(&["C", "A", "D", "B"], &[("Prelude", "std")]);
    assert_eq!(forward.bytes(), reversed.bytes());
    assert_eq!(forward.bytes(), scrambled.bytes());
    assert_eq!(forward.hash(), reversed.hash());
    assert_eq!(forward.hash(), scrambled.hash());

    for (outer, inner, spare) in [
        ("x", "x", "y"),
        ("a0", "a1", "a2"),
        ("zzz_outer", "aaa_inner", "mmm_unused"),
    ] {
        let src = format!(
            "module Scope exposing (f)\n\
             f : Int -> (Int, Int) -> Int\n\
             let f {outer} = fun ({inner}, {spare}) -> {inner}\n"
        );
        let module = lower_text("Scope", &src).expect("checked");
        let origins = BTreeMap::from([
            ("Prelude".to_owned(), "std".to_owned()),
            ("Scope".to_owned(), "workspace:vectors".to_owned()),
        ]);
        let body = canonical_body(&module.items[0], &origins).expect("body");
        assert_eq!(hex(body.bytes()), by_id["body.shadowed_inner"].cbor_hex);
        assert_eq!(
            hex(body.hash().as_bytes()),
            by_id["body.shadowed_inner"].digest_hex
        );
    }
}

#[test]
fn shuffle_recursive_graph_and_module_slices_preserve_code_groups() {
    let corpus = load_corpus();
    let by_id = vectors_by_id(&corpus);

    let even_id = CodeMemberId::value("workspace:mutual", "Mutual", "even");
    let odd_id = CodeMemberId::value("workspace:mutual", "Mutual", "odd");
    let even_body = LocalCodeDigest::Body(
        BodyHash::from_wire(&unhex(
            by_id["rec.mutual_even_body"]
                .wire_hex
                .as_deref()
                .expect("wire"),
        ))
        .expect("even BodyHash"),
    );
    let odd_body = LocalCodeDigest::Body(
        BodyHash::from_wire(&unhex(
            by_id["rec.mutual_odd_body_v1"]
                .wire_hex
                .as_deref()
                .expect("wire"),
        ))
        .expect("odd BodyHash"),
    );
    let nodes = [
        CodeGraphNode {
            id: odd_id.clone(),
            digest: odd_body,
            references: vec![even_id.clone(), even_id.clone()],
        },
        CodeGraphNode {
            id: even_id,
            digest: even_body,
            references: vec![odd_id],
        },
    ];
    let hashed: HashMap<CodeMemberId, CodeGraphNode> =
        nodes.iter().cloned().map(|n| (n.id.clone(), n)).collect();
    let shuffled_nodes: Vec<CodeGraphNode> = hashed.into_values().collect();
    let closed_a = condense_code_graph(&nodes, &BTreeMap::new());
    let closed_b = condense_code_graph(&shuffled_nodes, &BTreeMap::new());
    assert_eq!(closed_a, closed_b);
    let grp = &closed_a.groups()[0];
    assert_eq!(hex(grp.bytes()), by_id["rec.mutual_group_v1"].cbor_hex);
    assert_eq!(
        hex(grp.hash().as_bytes()),
        by_id["rec.mutual_group_v1"].digest_hex
    );

    let mod_a = lower_text(
        "ModA",
        "module ModA exposing (a)\na : Int -> Int\nlet a x = x + 1\n",
    )
    .expect("ModA");
    let mod_b = lower_text(
        "ModB",
        "module ModB exposing (b)\nb : Int -> Int\nlet b x = x * 2\n",
    )
    .expect("ModB");
    let provenance = provenance_from_origins(&BTreeMap::from([
        ("Prelude".to_owned(), "std".to_owned()),
        ("ModA".to_owned(), "workspace:shuffle".to_owned()),
        ("ModB".to_owned(), "workspace:shuffle".to_owned()),
    ]))
    .expect("provenance");
    assert_eq!(
        close_modules(&[mod_a.clone(), mod_b.clone()], &provenance),
        close_modules(&[mod_b, mod_a], &provenance)
    );
}
