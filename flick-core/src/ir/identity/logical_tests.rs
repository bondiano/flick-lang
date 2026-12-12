use std::collections::BTreeMap;
use std::io;
use std::path::{Path, PathBuf};

use super::{
    CborError, CborValue, DecodeLimits, DefId, FrameError, ModuleId, ModuleIdentity, ModuleRecord,
    PackageOrigins, QueryKey, SiteOrigin, TypeHash, TypeId, decode_canonical, encode_canonical,
    encode_frame, is_valid_logical_package,
};
use crate::diagnostics::{Code, Severity};
use crate::iface::{Decl, Entity, Export, Namespace};
use crate::project::{Compilation, Host, Project, check, compile, discover};
use crate::source::SourceMap;

mod applications;
mod policy;
mod relocation;

const _: () = {
    const fn assert_send_sync<T: Send + Sync + 'static>() {}
    assert_send_sync::<ModuleId>();
    assert_send_sync::<ModuleIdentity>();
    assert_send_sync::<DefId>();
    assert_send_sync::<TypeId>();
    assert_send_sync::<ModuleRecord>();
    assert_send_sync::<PackageOrigins>();
    assert_send_sync::<SiteOrigin>();
};

struct MemoryHost {
    root: PathBuf,
    files: BTreeMap<PathBuf, String>,
}

impl MemoryHost {
    fn new(root: &str, entries: &[(&str, &str)]) -> Self {
        let root = PathBuf::from(root);
        let files = entries
            .iter()
            .map(|(rel, content)| (root.join(rel), (*content).to_owned()))
            .collect();
        Self { root, files }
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

fn compile_memory_project(
    root: &str,
    files: &[(&str, &str)],
    entry_paths: &[&str],
) -> (Project, Compilation) {
    let host = MemoryHost::new(root, files);
    let mut sources = SourceMap::default();
    let project = discover(&host, &mut sources, Path::new(root), None)
        .expect("valid flick.toml")
        .expect("project discovered");
    let roots: Vec<PathBuf> = entry_paths
        .iter()
        .map(|rel| Path::new(root).join(rel))
        .collect();
    let (diagnostics, compilation) = compile(&host, &mut sources, Some(&project), &roots);
    let errors: Vec<_> = diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(errors.is_empty(), "unexpected compile errors: {errors:#?}");
    (project, compilation)
}

fn check_memory_project_errors(
    root: &str,
    files: &[(&str, &str)],
    entry_paths: &[&str],
) -> Vec<Code> {
    let host = MemoryHost::new(root, files);
    let mut sources = SourceMap::default();
    let project = discover(&host, &mut sources, Path::new(root), None)
        .expect("valid flick.toml")
        .expect("project discovered");
    let roots: Vec<PathBuf> = entry_paths
        .iter()
        .map(|rel| Path::new(root).join(rel))
        .collect();
    check(&host, &mut sources, Some(&project), &roots)
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| d.code)
        .collect()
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
        .unwrap_or_else(|| panic!("missing compiled module `{module_name}`"))
        .interface
        .find(namespace, name)
        .unwrap_or_else(|| {
            panic!("missing export `{name}` ({namespace:?}) in module `{module_name}`")
        })
}

fn module_id(package: &str, name: &str) -> ModuleId {
    ModuleId::try_new(package, name).expect("valid ModuleId")
}

fn manifest_with_pkg(pkg: &str) -> String {
    format!(
        "schema-version = 1\n\
         [project]\nkind = \"lib\"\n\
         [package]\nname = \"{pkg}\"\nversion = \"0.1.0\"\n"
    )
}

const HOM_CONTRACTS: &str = concat!(
    "module App.Contracts exposing (Source, Box)\n",
    "type module Source =\n",
    "  seed : String\n",
    "type module Box =\n",
    "  type Token\n",
    "  value : Token\n",
);

const HOM_ARGUMENT: &str = concat!(
    "module App.Argument exposing (seed)\n",
    "seed : String\n",
    "let seed = \"Ada\"\n",
);

const HOM_MAKE: &str = concat!(
    "module App.Make(S : App.Contracts.Source) : App.Contracts.Box\n",
    "type Token = Token String\n",
    "value : Token\n",
    "let value = Token S.seed\n",
);

#[test]
fn logical_package_validation_rejects_filesystem_paths_and_checkout_roots() {
    let valid = [
        "std",
        "workspace:billing",
        "client",
        "defining-package",
        "@acme/token-lib",
        "acme/lib",
        "token_lib@0.1.0#sha256:0123456789abcdef",
    ];
    for origin in valid {
        assert!(is_valid_logical_package(origin), "{origin}");
        assert!(ModuleId::try_new(origin, "App.Main").is_some(), "{origin}");
        assert!(PackageOrigins::new(origin).is_some(), "{origin}");
    }

    let invalid = [
        "",
        " ",
        " leading",
        "trailing ",
        "has space",
        "line\nbreak",
        "nul\0byte",
        "/tmp/checkout",
        "/home/dev/repo",
        "C:\\Users\\dev\\repo",
        "C:/Users/dev/repo",
        "d:relative",
        "D:",
        "./local",
        "../sibling",
        ".",
        "..",
        "a/../b",
        "a/./b",
        "~/repo",
        "~",
        "file:///tmp/repo",
        "FILE:/tmp/repo",
        "foo\\bar",
        "foo/",
        "foo//bar",
    ];
    for bad in invalid {
        assert!(!is_valid_logical_package(bad), "{bad:?}");
        assert!(ModuleId::try_new(bad, "App.Main").is_none(), "{bad:?}");
        assert!(PackageOrigins::new(bad).is_none(), "{bad:?}");
        let mut origins = PackageOrigins::empty();
        assert!(!origins.try_set_root(bad), "{bad:?}");
        assert!(!origins.try_add_dependency("dep", bad), "{bad:?}");

        let raw = ModuleId {
            package: bad.to_owned(),
            name: "App.Main".into(),
        };
        assert!(!raw.is_resolved(), "{bad:?}");
        assert!(raw.to_cbor().is_err(), "{bad:?}");
        assert!(raw.to_cbor_bytes().is_err(), "{bad:?}");
        assert!(ModuleIdentity::Source(raw).to_cbor_bytes().is_err());

        let crafted_module = encode_frame(
            ModuleId::DOMAIN,
            ModuleId::SCHEMA,
            &CborValue::Array(vec![CborValue::from(bad), CborValue::from("App.Main")]),
        )
        .expect("valid outer frame");
        assert!(ModuleId::from_cbor_bytes(&crafted_module, DecodeLimits::DEFAULT).is_err());

        let crafted_def = encode_frame(
            DefId::DOMAIN,
            DefId::SCHEMA,
            &CborValue::Array(vec![
                CborValue::from(bad),
                CborValue::from("App.Main"),
                CborValue::Unsigned(1),
                CborValue::from("UserId"),
                CborValue::Unsigned(6),
                CborValue::Null,
            ]),
        )
        .expect("valid outer frame");
        assert!(DefId::from_cbor_bytes(&crafted_def, DecodeLimits::DEFAULT).is_err());
    }
}

#[test]
fn canonical_cbor_round_trips_module_and_def_identities() {
    let mod_id = module_id("acme/app", "App.Ids");
    let mod_bytes = mod_id.to_cbor_bytes().expect("ModuleId encodes");
    let raw = decode_canonical(&mod_bytes, DecodeLimits::DEFAULT).expect("canonical CBOR");
    assert_eq!(encode_canonical(&raw), mod_bytes);
    assert_eq!(
        ModuleId::from_cbor_bytes(&mod_bytes, DecodeLimits::DEFAULT),
        Ok(mod_id.clone())
    );
    assert_eq!(
        mod_id.digest().expect("digest"),
        *blake3::hash(&mod_bytes).as_bytes()
    );

    let source_identity = ModuleIdentity::Source(mod_id);
    let app_identity = ModuleIdentity::Application {
        template: module_id("acme/lib", "Lib.Make"),
        site: module_id("acme/app", "App.Sites.SiteA"),
    };
    for identity in [&source_identity, &app_identity] {
        let bytes = identity.to_cbor_bytes().expect("ModuleIdentity encodes");
        let parsed = decode_canonical(&bytes, DecodeLimits::DEFAULT).expect("canonical CBOR");
        assert_eq!(encode_canonical(&parsed), bytes);
        assert_eq!(
            ModuleIdentity::from_cbor_bytes(&bytes, DecodeLimits::DEFAULT),
            Ok(identity.clone())
        );
    }
    assert_ne!(
        source_identity.digest().expect("source digest"),
        app_identity.digest().expect("app digest")
    );

    let all_namespaces = [Namespace::Value, Namespace::Type, Namespace::Constructor];
    let all_decls = [
        Decl::Let,
        Decl::Foreign,
        Decl::Blocked,
        Decl::Method,
        Decl::Adt,
        Decl::Alias,
        Decl::Opaque,
        Decl::Abstract,
        Decl::ModuleType,
        Decl::Error,
        Decl::Kind,
        Decl::KindMember,
        Decl::TypeLet,
        Decl::Service,
        Decl::Class,
        Decl::Constructor,
    ];
    let site = module_id("acme/app", "App.Sites.SiteA");
    for namespace in all_namespaces {
        for decl in all_decls {
            for application in [None, Some(site.clone())] {
                let def = DefId::try_new(
                    "acme/lib",
                    Entity {
                        module: "Lib.Defs".into(),
                        namespace,
                        name: "Item".into(),
                    },
                    decl,
                    application,
                )
                .expect("valid DefId");
                let bytes = def.to_cbor_bytes();
                let parsed =
                    decode_canonical(&bytes, DecodeLimits::DEFAULT).expect("canonical CBOR");
                assert_eq!(encode_canonical(&parsed), bytes);
                assert_eq!(
                    DefId::from_cbor_bytes(&bytes, DecodeLimits::DEFAULT),
                    Ok(def.clone())
                );
                assert_eq!(def.digest(), *blake3::hash(&bytes).as_bytes());
                let qk = def.query_key("typecheck.export.v1");
                assert_eq!(qk.to_wire()[..4], [1, 1, QueryKey::DOMAIN_TAG, 1]);
                assert_eq!(QueryKey::from_wire(&qk.to_wire()), Ok(qk));

                let expected_nominal = namespace == Namespace::Type
                    && matches!(
                        decl,
                        Decl::Adt | Decl::Opaque | Decl::Abstract | Decl::Error | Decl::Service
                    );
                let maybe_type = TypeId::from_definition(def);
                assert_eq!(maybe_type.is_some(), expected_nominal);
                if let Some(type_id) = maybe_type {
                    let type_bytes = type_id.to_cbor_bytes();
                    let type_parsed = decode_canonical(&type_bytes, DecodeLimits::DEFAULT)
                        .expect("canonical CBOR");
                    assert_eq!(encode_canonical(&type_parsed), type_bytes);
                    assert_eq!(
                        TypeId::from_cbor_bytes(&type_bytes, DecodeLimits::DEFAULT),
                        Ok(type_id.clone())
                    );
                    let th = type_id.type_hash();
                    assert_eq!(th.to_wire()[..4], [1, 1, TypeHash::DOMAIN_TAG, 1]);
                    assert_eq!(TypeHash::from_wire(&th.to_wire()), Ok(th));
                }
            }
        }
    }
}

#[test]
fn canonical_cbor_rejects_wrong_domain_schema_tags_and_trailing_bytes() {
    let nominal_def = DefId::try_new(
        "acme/app",
        Entity {
            module: "App.Ids".into(),
            namespace: Namespace::Type,
            name: "UserId".into(),
        },
        Decl::Opaque,
        None,
    )
    .expect("valid DefId");
    let def_bytes = nominal_def.to_cbor_bytes();
    let type_id = TypeId::from_definition(nominal_def).expect("nominal TypeId");
    let type_bytes = type_id.to_cbor_bytes();

    assert!(matches!(
        DefId::from_cbor_bytes(&type_bytes, DecodeLimits::DEFAULT),
        Err(FrameError::UnknownDomain { .. })
    ));
    assert!(matches!(
        TypeId::from_cbor_bytes(&def_bytes, DecodeLimits::DEFAULT),
        Err(FrameError::UnknownDomain { .. })
    ));

    let alias_def = DefId::try_new(
        "acme/app",
        Entity {
            module: "App.Ids".into(),
            namespace: Namespace::Type,
            name: "Plain".into(),
        },
        Decl::Alias,
        None,
    )
    .expect("valid alias DefId");
    let bad_type_frame =
        encode_frame(TypeId::DOMAIN, TypeId::SCHEMA, &alias_def.to_cbor()).expect("outer frame");
    assert!(matches!(
        TypeId::from_cbor_bytes(&bad_type_frame, DecodeLimits::DEFAULT),
        Err(FrameError::Cbor(CborError::InvalidSemanticValue(_)))
    ));

    let future_schema = encode_frame(DefId::DOMAIN, 2, &alias_def.to_cbor()).expect("outer frame");
    assert!(matches!(
        DefId::from_cbor_bytes(&future_schema, DecodeLimits::DEFAULT),
        Err(FrameError::UnknownSchema { found: 2, .. })
    ));

    let bad_decl_tag = encode_frame(
        DefId::DOMAIN,
        DefId::SCHEMA,
        &CborValue::Array(vec![
            CborValue::from("acme/app"),
            CborValue::from("App.Ids"),
            CborValue::Unsigned(1),
            CborValue::from("Bad"),
            CborValue::Unsigned(99),
            CborValue::Null,
        ]),
    )
    .expect("outer frame");
    assert!(matches!(
        DefId::from_cbor_bytes(&bad_decl_tag, DecodeLimits::DEFAULT),
        Err(FrameError::Cbor(CborError::InvalidSemanticValue(_)))
    ));

    let mut with_trailing = alias_def.to_cbor_bytes();
    with_trailing.push(0x00);
    assert!(matches!(
        DefId::from_cbor_bytes(&with_trailing, DecodeLimits::DEFAULT),
        Err(FrameError::Cbor(CborError::TrailingBytes { .. }))
    ));
}
