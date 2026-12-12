use super::{
    HOM_ARGUMENT, HOM_CONTRACTS, HOM_MAKE, compile_memory_project, find_export, manifest_with_pkg,
};
use crate::iface::{Decl, Namespace};
use crate::ir::identity::{DefId, TypeId};
use crate::project::Compilation;

#[test]
fn q3_v1_rename_move_package_and_namespace_changes_alter_identities() {
    let alpha_manifest = manifest_with_pkg("acme/alpha");
    let beta_manifest = manifest_with_pkg("acme/beta");
    let base_src = "module App.V1 exposing (Token(..), token)\n\
                    type Token = Token Int\n\
                    token : Token\nlet token = Token 1\n";

    let (p_base, c_base) = compile_memory_project(
        "/p",
        &[("flick.toml", &alpha_manifest), ("src/App/V1.fl", base_src)],
        &["src/App/V1.fl"],
    );
    let prov_base = c_base
        .module_provenance_for_project(&p_base, None)
        .expect("base provenance");
    let base_type_def = DefId::from_export(
        find_export(&c_base, "App.V1", Namespace::Type, "Token"),
        &prov_base,
    )
    .expect("Type DefId");
    let base_type_id = TypeId::from_definition(base_type_def.clone()).expect("ADT TypeId");
    let base_ctor_def = DefId::from_export(
        find_export(&c_base, "App.V1", Namespace::Constructor, "Token"),
        &prov_base,
    )
    .expect("Constructor DefId");
    let base_val_def = DefId::from_export(
        find_export(&c_base, "App.V1", Namespace::Value, "token"),
        &prov_base,
    )
    .expect("Value DefId");

    assert_ne!(base_type_def, base_ctor_def);
    assert_ne!(base_type_def.to_cbor_bytes(), base_ctor_def.to_cbor_bytes());
    assert_ne!(base_type_def.digest(), base_ctor_def.digest());
    assert!(TypeId::from_definition(base_ctor_def).is_none());
    assert!(TypeId::from_definition(base_val_def).is_none());

    let renamed_src = "module App.V1 exposing (Badge(..))\ntype Badge = Badge Int\n";
    let (p_ren, c_ren) = compile_memory_project(
        "/p",
        &[
            ("flick.toml", &alpha_manifest),
            ("src/App/V1.fl", renamed_src),
        ],
        &["src/App/V1.fl"],
    );
    let prov_ren = c_ren
        .module_provenance_for_project(&p_ren, None)
        .expect("renamed provenance");
    let renamed = TypeId::from_export(
        find_export(&c_ren, "App.V1", Namespace::Type, "Badge"),
        &prov_ren,
    )
    .expect("Badge TypeId");
    assert_ne!(renamed, base_type_id);
    assert_ne!(renamed.type_hash(), base_type_id.type_hash());

    let moved_src = "module App.V2 exposing (Token(..))\ntype Token = Token Int\n";
    let (p_mov, c_mov) = compile_memory_project(
        "/p",
        &[
            ("flick.toml", &alpha_manifest),
            ("src/App/V2.fl", moved_src),
        ],
        &["src/App/V2.fl"],
    );
    let prov_mov = c_mov
        .module_provenance_for_project(&p_mov, None)
        .expect("moved provenance");
    let moved = TypeId::from_export(
        find_export(&c_mov, "App.V2", Namespace::Type, "Token"),
        &prov_mov,
    )
    .expect("moved Token TypeId");
    assert_ne!(moved, base_type_id);
    assert_ne!(moved.type_hash(), base_type_id.type_hash());

    let (p_pkg, c_pkg) = compile_memory_project(
        "/p",
        &[("flick.toml", &beta_manifest), ("src/App/V1.fl", base_src)],
        &["src/App/V1.fl"],
    );
    let prov_pkg = c_pkg
        .module_provenance_for_project(&p_pkg, None)
        .expect("beta provenance");
    let beta_type = TypeId::from_export(
        find_export(&c_pkg, "App.V1", Namespace::Type, "Token"),
        &prov_pkg,
    )
    .expect("beta Token TypeId");
    assert_ne!(beta_type, base_type_id);
    assert_ne!(beta_type.type_hash(), base_type_id.type_hash());
}

#[test]
fn q3_v1_declaration_kind_reexport_and_application_site_policy() {
    let alpha_manifest = manifest_with_pkg("acme/alpha");
    let beta_manifest = manifest_with_pkg("acme/beta");
    let compile_token = |source: &str| {
        let (p, c) = compile_memory_project(
            "/p",
            &[("flick.toml", &alpha_manifest), ("src/App/V1.fl", source)],
            &["src/App/V1.fl"],
        );
        let prov = c.module_provenance_for_project(&p, None).expect("prov");
        TypeId::from_export(find_export(&c, "App.V1", Namespace::Type, "Token"), &prov)
            .expect("Token TypeId")
    };

    let adt = compile_token("module App.V1 exposing (Token(..))\ntype Token = Token Int\n");
    let opaque = compile_token("module App.V1 exposing (Token)\nopaque type alias Token = Int\n");
    let abstract_ty = compile_token("module App.V1 exposing (Token)\ntype Token\n");
    let error_ty = compile_token("module App.V1 exposing (Token)\ntype error Token = Token\n");
    assert_eq!(adt.definition().declaration(), Decl::Adt);
    assert_eq!(opaque.definition().declaration(), Decl::Opaque);
    assert_eq!(abstract_ty.definition().declaration(), Decl::Abstract);
    assert_eq!(error_ty.definition().declaration(), Decl::Error);
    for (i, lhs) in [&adt, &opaque, &abstract_ty, &error_ty].iter().enumerate() {
        for (j, rhs) in [&adt, &opaque, &abstract_ty, &error_ty].iter().enumerate() {
            if i != j {
                assert_ne!(lhs, rhs);
                assert_ne!(lhs.type_hash(), rhs.type_hash());
            }
        }
    }

    let facade_src = "module App.Facade exposing (Token, Int)\n\
                      import App.V1 exposing (Token)\n\
                      import Prelude exposing (Int)\n";
    let (p_fac, c_fac) = compile_memory_project(
        "/p",
        &[
            ("flick.toml", &alpha_manifest),
            (
                "src/App/V1.fl",
                "module App.V1 exposing (Token(..))\ntype Token = Token Int\n",
            ),
            ("src/App/Facade.fl", facade_src),
        ],
        &["src/App/Facade.fl"],
    );
    let origins = Compilation::package_origins_for_project(&p_fac, None)
        .expect("origins")
        .with_builtins();
    let prov_fac = c_fac.module_provenance(&origins);
    let reexported = TypeId::from_export(
        find_export(&c_fac, "App.Facade", Namespace::Type, "Token"),
        &prov_fac,
    )
    .expect("re-exported Token");
    assert_eq!(reexported, adt);
    assert_eq!(reexported.to_cbor_bytes(), adt.to_cbor_bytes());

    let reexported_int = TypeId::from_export(
        find_export(&c_fac, "App.Facade", Namespace::Type, "Int"),
        &prov_fac,
    )
    .expect("re-exported Prelude.Int");
    assert_eq!(reexported_int.definition().origin(), "std");
    assert_eq!(reexported_int.definition().entity().module, "Prelude");

    let site_token = |pkg_manifest: &str, site_name: &str| {
        let instances = format!(
            "module App.Sites exposing ({site_name})\nmodule {site_name} = App.Make(App.Argument)\n"
        );
        let (p, c) = compile_memory_project(
            "/p",
            &[
                ("flick.toml", pkg_manifest),
                ("src/App/Contracts.fl", HOM_CONTRACTS),
                ("src/App/Argument.fl", HOM_ARGUMENT),
                ("src/App/Make.fl", HOM_MAKE),
                ("src/App/Sites.fl", &instances),
            ],
            &["src/App/Sites.fl"],
        );
        let prov = c.module_provenance_for_project(&p, None).expect("prov");
        let full_site = format!("App.Sites.{site_name}");
        TypeId::from_export(find_export(&c, &full_site, Namespace::Type, "Token"), &prov)
            .expect("site Token TypeId")
    };
    let site_alpha = site_token(&alpha_manifest, "SiteA");
    let site_renamed = site_token(&alpha_manifest, "SiteRenamed");
    let site_beta = site_token(&beta_manifest, "SiteA");
    assert_ne!(site_alpha, site_renamed);
    assert_ne!(site_alpha.type_hash(), site_renamed.type_hash());
    assert_ne!(site_alpha, site_beta);
    assert_ne!(site_alpha.type_hash(), site_beta.type_hash());
}
