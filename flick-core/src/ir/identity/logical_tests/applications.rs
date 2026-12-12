use super::{
    HOM_ARGUMENT, HOM_CONTRACTS, HOM_MAKE, check_memory_project_errors, compile_memory_project,
    find_export, manifest_with_pkg, module_id,
};
use crate::diagnostics::codes;
use crate::iface::{Decl, Namespace};
use crate::ir::identity::{DefId, ModuleIdentity, TypeId};

const GEN_TOKEN_FILES: &[(&str, &str)] = &[
    (
        "src/App/Contracts.fl",
        concat!(
            "module App.Contracts exposing (Source)\n",
            "type module Source =\n",
            "  seed : String\n",
        ),
    ),
    (
        "src/App/Argument.fl",
        concat!(
            "module App.Argument exposing (seed)\n",
            "seed : String\n",
            "let seed = \"Ada\"\n",
        ),
    ),
    (
        "src/App/Make.fl",
        concat!(
            "module App.Make(S : App.Contracts.Source) : Result\n",
            "type Token = Token String\n",
            "value : Token\n",
            "let value = Token S.seed\n",
            "type module Result =\n",
            "  type Token\n",
            "  value : Token\n",
        ),
    ),
    (
        "src/App/Instances.fl",
        "module App.Instances exposing (SiteA, SiteB)\n\
         module SiteA = App.Make(App.Argument)\n\
         module SiteB = App.Make(App.Argument)\n",
    ),
    (
        "src/App/Producer.fl",
        "module App.Producer exposing (value)\n\
         import App.Instances.SiteA as A\n\
         value : A.Token\nlet value = A.value\n",
    ),
    (
        "src/App/Consumer.fl",
        "module App.Consumer exposing (value)\n\
         import App.Instances.SiteA as A\n\
         import App.Producer\n\
         value : A.Token\nlet value = App.Producer.value\n",
    ),
    (
        "src/App/Facade.fl",
        "module App.Facade exposing (Token, value)\n\
         import App.Instances.SiteA exposing (Token, value)\n",
    ),
];

const HOM_WRAP: &str = concat!(
    "module App.Wrap(B : App.Contracts.Box) : Wrapped\n",
    "type WrappedToken = WrappedToken B.Token\n",
    "wrapped : WrappedToken\n",
    "let wrapped = WrappedToken B.value\n",
    "type module Wrapped =\n",
    "  type WrappedToken\n",
    "  wrapped : WrappedToken\n",
);

#[test]
fn generative_module_applications_distinguish_sites_and_preserve_requeried_identity() {
    let manifest = manifest_with_pkg("acme/tokens");
    let mut base_files = vec![("flick.toml", manifest.as_str())];
    base_files.extend_from_slice(GEN_TOKEN_FILES);

    let (project, compilation) = compile_memory_project(
        "/p",
        &base_files,
        &[
            "src/App/Instances.fl",
            "src/App/Consumer.fl",
            "src/App/Facade.fl",
        ],
    );
    let provenance = compilation
        .module_provenance_for_project(&project, None)
        .expect("project provenance");

    let first_site_token = TypeId::from_export(
        find_export(
            &compilation,
            "App.Instances.SiteA",
            Namespace::Type,
            "Token",
        ),
        &provenance,
    )
    .expect("SiteA.Token TypeId");
    let second_site_token = TypeId::from_export(
        find_export(
            &compilation,
            "App.Instances.SiteB",
            Namespace::Type,
            "Token",
        ),
        &provenance,
    )
    .expect("SiteB.Token TypeId");
    let facade_token = TypeId::from_export(
        find_export(&compilation, "App.Facade", Namespace::Type, "Token"),
        &provenance,
    )
    .expect("Facade re-exported SiteA.Token TypeId");

    assert_eq!(first_site_token.definition().origin(), "acme/tokens");
    assert_eq!(first_site_token.definition().entity().module, "App.Make");
    assert_eq!(first_site_token.definition().declaration(), Decl::Adt);
    assert!(
        compilation
            .modules
            .iter()
            .find(|m| m.name == "App.Instances.SiteA")
            .expect("SiteA compiled")
            .interface
            .find(Namespace::Constructor, "Token")
            .is_none()
    );
    assert_eq!(
        first_site_token.definition().application(),
        Some(&module_id("acme/tokens", "App.Instances.SiteA"))
    );
    assert_eq!(
        second_site_token.definition().application(),
        Some(&module_id("acme/tokens", "App.Instances.SiteB"))
    );
    assert_ne!(first_site_token, second_site_token);
    assert_ne!(first_site_token.type_hash(), second_site_token.type_hash());
    assert_ne!(
        first_site_token.query_key("abstract.token.v1"),
        second_site_token.query_key("abstract.token.v1")
    );
    assert_eq!(facade_token, first_site_token);

    let (project_requery, comp_requery) =
        compile_memory_project("/relocated-checkout", &base_files, &["src/App/Consumer.fl"]);
    let prov_requery = comp_requery
        .module_provenance_for_project(&project_requery, None)
        .expect("re-queried provenance");
    let requeried = TypeId::from_export(
        find_export(
            &comp_requery,
            "App.Instances.SiteA",
            Namespace::Type,
            "Token",
        ),
        &prov_requery,
    )
    .expect("re-queried SiteA.Token");
    assert_eq!(requeried, first_site_token);
    assert_eq!(requeried.to_cbor_bytes(), first_site_token.to_cbor_bytes());
    assert_eq!(requeried.type_hash(), first_site_token.type_hash());

    let bad = "module App.Bad exposing (value)\n\
               import App.Instances.SiteA as A\n\
               import App.Instances.SiteB as B\n\
               value : B.Token\nlet value = A.value\n";
    let mut bad_files = base_files;
    bad_files.push(("src/App/Bad.fl", bad));
    assert_eq!(
        check_memory_project_errors("/p", &bad_files, &["src/App/Bad.fl"]),
        [codes::T003]
    );
}

#[test]
fn generative_provider_roles_produce_distinct_service_type_ids() {
    let manifest = manifest_with_pkg("acme/stores");
    let store_contracts = concat!(
        "module App.StoreContracts exposing (StoreConfig, StoreRole)\n",
        "type module StoreConfig =\n",
        "  prefix : String\n",
        "type module StoreRole =\n",
        "  service Store =\n",
        "    get : String ->{} Option String\n",
    );
    let primary_cfg = concat!(
        "module App.PrimaryConfig exposing (prefix)\n",
        "prefix : String\n",
        "let prefix = \"primary\"\n",
    );
    let replica_cfg = concat!(
        "module App.ReplicaConfig exposing (prefix)\n",
        "prefix : String\n",
        "let prefix = \"replica\"\n",
    );
    let make_store = concat!(
        "module App.MakeStore(C : App.StoreContracts.StoreConfig) : App.StoreContracts.StoreRole\n",
        "service Store =\n",
        "  get : String ->{} Option String\n",
    );
    let stores = concat!(
        "module App.Stores exposing (Primary, Replica, read_both)\n",
        "module Primary = App.MakeStore(App.PrimaryConfig)\n",
        "module Replica = App.MakeStore(App.ReplicaConfig)\n",
        "read_both : String ->{Primary.Store, Replica.Store} (Option String, Option String)\n",
        "let read_both key = (Primary.Store.get key, Replica.Store.get key)\n",
    );
    let (project, compilation) = compile_memory_project(
        "/p",
        &[
            ("flick.toml", &manifest),
            ("src/App/StoreContracts.fl", store_contracts),
            ("src/App/PrimaryConfig.fl", primary_cfg),
            ("src/App/ReplicaConfig.fl", replica_cfg),
            ("src/App/MakeStore.fl", make_store),
            ("src/App/Stores.fl", stores),
        ],
        &["src/App/Stores.fl"],
    );
    let provenance = compilation
        .module_provenance_for_project(&project, None)
        .expect("stores provenance");
    let primary_store = TypeId::from_export(
        find_export(&compilation, "App.Stores.Primary", Namespace::Type, "Store"),
        &provenance,
    )
    .expect("Primary.Store TypeId");
    let replica_store = TypeId::from_export(
        find_export(&compilation, "App.Stores.Replica", Namespace::Type, "Store"),
        &provenance,
    )
    .expect("Replica.Store TypeId");
    assert_eq!(primary_store.definition().declaration(), Decl::Service);
    assert_ne!(primary_store, replica_store);
    assert_ne!(primary_store.type_hash(), replica_store.type_hash());
}

#[test]
fn anonymous_hom_expressions_are_omitted_while_named_sites_and_sources_survive() {
    let manifest = manifest_with_pkg("acme/hom");
    let instances = "module App.Instances exposing (Outer)\n\
                     module Outer = App.Wrap(App.Make(App.Argument))\n";
    let named_source = "module App.HomExpression0 exposing (LiteralToken)\n\
                        type LiteralToken = LiteralToken Int\n";

    let (project, compilation) = compile_memory_project(
        "/p",
        &[
            ("flick.toml", &manifest),
            ("src/App/Contracts.fl", HOM_CONTRACTS),
            ("src/App/Argument.fl", HOM_ARGUMENT),
            ("src/App/Make.fl", HOM_MAKE),
            ("src/App/Wrap.fl", HOM_WRAP),
            ("src/App/Instances.fl", instances),
            ("src/App/HomExpression0.fl", named_source),
        ],
        &["src/App/Instances.fl", "src/App/HomExpression0.fl"],
    );
    let provenance = compilation
        .module_provenance_for_project(&project, None)
        .expect("project provenance");

    let anonymous_modules: Vec<&str> = compilation
        .modules
        .iter()
        .map(|m| m.name.as_str())
        .filter(|name| name.starts_with("App.Instances.HomExpression"))
        .collect();
    assert!(!anonymous_modules.is_empty());
    for anon in &anonymous_modules {
        assert!(!provenance.contains_key(*anon), "must omit `{anon}`");
        let anon_mod = compilation
            .modules
            .iter()
            .find(|m| m.name == *anon)
            .expect("anonymous compiled module");
        for export in &anon_mod.interface.exports {
            if export.entity.module == *anon {
                assert!(DefId::from_export(export, &provenance).is_none());
            }
        }
    }

    assert_eq!(
        provenance.get("App.Instances.Outer"),
        Some(&ModuleIdentity::Application {
            template: module_id("acme/hom", "App.Wrap"),
            site: module_id("acme/hom", "App.Instances.Outer"),
        })
    );
    let outer_token = TypeId::from_export(
        find_export(
            &compilation,
            "App.Instances.Outer",
            Namespace::Type,
            "WrappedToken",
        ),
        &provenance,
    )
    .expect("Outer.WrappedToken TypeId");
    assert_eq!(
        outer_token.definition().application(),
        Some(&module_id("acme/hom", "App.Instances.Outer"))
    );

    assert_eq!(
        provenance.get("App.HomExpression0"),
        Some(&ModuleIdentity::Source(module_id(
            "acme/hom",
            "App.HomExpression0"
        )))
    );
    let literal_token = TypeId::from_export(
        find_export(
            &compilation,
            "App.HomExpression0",
            Namespace::Type,
            "LiteralToken",
        ),
        &provenance,
    )
    .expect("App.HomExpression0.LiteralToken TypeId");
    assert!(literal_token.definition().application().is_none());
}

#[test]
fn annotated_named_applications_resolve_template_without_leaking_intermediates() {
    let manifest = manifest_with_pkg("acme/hom");
    let instances = "module App.Instances exposing (SealedA, SealedB)\n\
                     module SealedA : App.Contracts.Box = App.Make(App.Argument)\n\
                     module SealedB : App.Contracts.Box = App.Make(App.Argument)\n";

    let (project, compilation) = compile_memory_project(
        "/p",
        &[
            ("flick.toml", &manifest),
            ("src/App/Contracts.fl", HOM_CONTRACTS),
            ("src/App/Argument.fl", HOM_ARGUMENT),
            ("src/App/Make.fl", HOM_MAKE),
            ("src/App/Instances.fl", instances),
        ],
        &["src/App/Instances.fl"],
    );
    let provenance = compilation
        .module_provenance_for_project(&project, None)
        .expect("project provenance");

    for module in &compilation.modules {
        if module.name.starts_with("App.Instances.HomExpression") {
            assert!(!provenance.contains_key(&module.name));
        }
    }
    assert_eq!(
        provenance.get("App.Instances.SealedA"),
        Some(&ModuleIdentity::Application {
            template: module_id("acme/hom", "App.Make"),
            site: module_id("acme/hom", "App.Instances.SealedA"),
        })
    );
    assert_eq!(
        provenance.get("App.Instances.SealedB"),
        Some(&ModuleIdentity::Application {
            template: module_id("acme/hom", "App.Make"),
            site: module_id("acme/hom", "App.Instances.SealedB"),
        })
    );
    let sealed_a = TypeId::from_export(
        find_export(
            &compilation,
            "App.Instances.SealedA",
            Namespace::Type,
            "Token",
        ),
        &provenance,
    )
    .expect("SealedA.Token TypeId");
    let sealed_b = TypeId::from_export(
        find_export(
            &compilation,
            "App.Instances.SealedB",
            Namespace::Type,
            "Token",
        ),
        &provenance,
    )
    .expect("SealedB.Token TypeId");
    assert_ne!(sealed_a, sealed_b);
    assert_ne!(sealed_a.type_hash(), sealed_b.type_hash());
}
