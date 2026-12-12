use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::{env, fs, io, process};

use super::{check_memory_project_errors, compile_memory_project, find_export, manifest_with_pkg};
use crate::diagnostics::{Severity, codes};
use crate::iface::{Decl, Namespace, StaticCapture, StaticMember};
use crate::ir::identity::{
    DefId, ModuleIdentity, ModuleRecord, PackageOrigins, SiteOrigin, TypeId, extract_provenance,
    interface_def_ids, interface_type_ids,
};
use crate::project::lock::{LOCK_FILE, Lock};
use crate::project::{Host, compile, discover};
use crate::source::SourceMap;

#[derive(Debug, Eq, PartialEq)]
struct DefSnapshot {
    id: DefId,
    cbor: Vec<u8>,
    digest: [u8; 32],
    query_wire: [u8; 36],
}

#[derive(Debug, Eq, PartialEq)]
struct TypeSnapshot {
    id: TypeId,
    cbor: Vec<u8>,
    digest: [u8; 32],
    type_hash_wire: [u8; 36],
}

struct CheckoutSnapshot {
    provenance: BTreeMap<String, ModuleIdentity>,
    defs: BTreeMap<(String, Namespace, String), DefSnapshot>,
    types: BTreeMap<(String, String), TypeSnapshot>,
}

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(label: &str) -> Self {
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let pid = process::id();
        let path = env::temp_dir().join(format!("flick-caci-1424-{label}-{pid}-{id}"));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp test directory");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

struct DiskHost {
    root: PathBuf,
}

impl Host for DiskHost {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        fs::read(path)
    }

    fn display(&self, path: &Path) -> String {
        path.strip_prefix(&self.root)
            .unwrap_or(path)
            .display()
            .to_string()
    }
}

fn write_files(base: &Path, entries: &[(&str, &str)]) {
    for (rel, contents) in entries {
        let path = base.join(rel);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).expect("create parent directories");
        }
        fs::write(&path, contents).expect("write fixture file");
    }
}

const LOCKED_LIB_FILES: &[(&str, &str)] = &[
    (
        "token_lib/flick.toml",
        "schema-version = 1\n\
         [project]\nkind = \"lib\"\n\
         [package]\nname = \"token_lib\"\nversion = \"0.1.0\"\n",
    ),
    (
        "token_lib/src/Lib/Contracts.fl",
        concat!(
            "module Lib.Contracts exposing (Source)\n",
            "type module Source =\n",
            "  seed : String\n",
        ),
    ),
    (
        "token_lib/src/Lib/Make.fl",
        concat!(
            "module Lib.Make(S : Lib.Contracts.Source) : Result\n",
            "type Token = Token String\n",
            "value : Token\n",
            "let value = Token S.seed\n",
            "type module Result =\n",
            "  type Token\n",
            "  value : Token\n",
        ),
    ),
    (
        "token_lib/src/Lib/Ids.fl",
        "module Lib.Ids exposing (UserId, OrderId, user, order)\n\
         opaque type alias UserId = Int\n\
         opaque type alias OrderId = Int\n\
         user : UserId\nlet user = 1\n\
         order : OrderId\nlet order = 2\n",
    ),
];

const LOCKED_APP_FILES: &[(&str, &str)] = &[
    (
        "app/flick.toml",
        "schema-version = 1\n\
         [project]\nkind = \"lib\"\n\
         [package]\nname = \"acme/app\"\nversion = \"0.1.0\"\n\
         [dependencies]\n\
         token_lib = { path = \"../token_lib\" }\n",
    ),
    (
        "app/src/App/Arg.fl",
        "module App.Arg exposing (seed)\nseed : String\nlet seed = \"Ada\"\n",
    ),
    (
        "app/src/App/Sites.fl",
        "module App.Sites exposing (SiteA, SiteB)\n\
         module SiteA = Lib.Make(App.Arg)\n\
         module SiteB = Lib.Make(App.Arg)\n",
    ),
    (
        "app/src/App/Facade.fl",
        "module App.Facade exposing (Token, value, UserId)\n\
         import App.Sites.SiteA exposing (Token, value)\n\
         import Lib.Ids exposing (UserId)\n",
    ),
    (
        "app/src/App/Consumer.fl",
        "module App.Consumer exposing (roundtrip)\n\
         import App.Sites.SiteA as A\n\
         import App.Facade as F\n\
         roundtrip : A.Token\n\
         let roundtrip = F.value\n",
    ),
];

fn write_locked_checkout(root: &Path) {
    let lock_text = format!(
        "version = 1\n\n\
         [[package]]\n\
         name = \"pinned_dep\"\n\
         version = \"1.2.3\"\n\
         source = \"url+https://example.test/pinned.tgz\"\n\
         checksum = \"sha256:{}\"\n\n\
         [[backend]]\n\
         id = \"flick/js\"\n\
         version = \"1.0.0\"\n\
         sha256 = \"{}\"\n\
         url = \"https://example.test/js.wasm\"\n",
        "11".repeat(32),
        "22".repeat(32),
    );
    write_files(root, LOCKED_LIB_FILES);
    write_files(root, LOCKED_APP_FILES);
    write_files(root, &[("app/flick.lock", lock_text.as_str())]);
}

fn compile_checkout_snapshot(checkout_root: &Path, order: &[&str]) -> CheckoutSnapshot {
    let app_dir = checkout_root.join("app");
    let host = DiskHost {
        root: checkout_root.to_path_buf(),
    };
    let mut sources = SourceMap::default();
    let project = discover(&host, &mut sources, &app_dir, None)
        .expect("valid manifest")
        .expect("discovered app project");
    let lock_path = app_dir.join(LOCK_FILE);
    let lock_bytes = host.read(&lock_path).expect("read flick.lock");
    let (lock_file, utf8) = sources.add_bytes(host.display(&lock_path), lock_bytes);
    assert!(utf8.is_none());
    let lock = Lock::parse(&sources.get(lock_file).text, lock_file).expect("valid lock");
    let roots: Vec<PathBuf> = order.iter().map(|rel| app_dir.join(rel)).collect();
    let (diagnostics, compilation) = compile(&host, &mut sources, Some(&project), &roots);
    let errors: Vec<_> = diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(errors.is_empty(), "compile errors: {errors:#?}");
    let provenance = compilation
        .module_provenance_for_project(&project, Some(&lock))
        .expect("provenance from manifest + lock");

    let mut defs = BTreeMap::new();
    let mut types = BTreeMap::new();
    for module in &compilation.modules {
        for ((ns, name), id) in interface_def_ids(&module.interface, &provenance) {
            let snapshot = DefSnapshot {
                cbor: id.to_cbor_bytes(),
                digest: id.digest(),
                query_wire: id.query_key("def.resolve.v1").to_wire(),
                id,
            };
            defs.insert((module.name.clone(), ns, name), snapshot);
        }
        for (name, id) in interface_type_ids(&module.interface, &provenance) {
            let snapshot = TypeSnapshot {
                cbor: id.to_cbor_bytes(),
                digest: id.digest(),
                type_hash_wire: id.type_hash().to_wire(),
                id,
            };
            types.insert((module.name.clone(), name), snapshot);
        }
    }
    CheckoutSnapshot {
        provenance,
        defs,
        types,
    }
}

#[test]
fn relocated_locked_checkout_and_shuffled_order_produce_byte_identical_identities() {
    let checkout_a = TempDir::new("checkout-alpha");
    let checkout_b = TempDir::new("checkout-beta");
    let root_a = checkout_a.path().to_path_buf();
    let root_b = checkout_b.path().join("nested").join("deep").join("mirror");
    write_locked_checkout(&root_a);
    write_locked_checkout(&root_b);

    let snap_a = compile_checkout_snapshot(
        &root_a,
        &[
            "src/App/Sites.fl",
            "src/App/Facade.fl",
            "src/App/Consumer.fl",
            "src/App/Arg.fl",
        ],
    );
    let snap_b = compile_checkout_snapshot(
        &root_b,
        &[
            "src/App/Arg.fl",
            "src/App/Consumer.fl",
            "src/App/Facade.fl",
            "src/App/Sites.fl",
        ],
    );

    assert_eq!(snap_a.provenance, snap_b.provenance);
    assert_eq!(snap_a.defs, snap_b.defs);
    assert_eq!(snap_a.types, snap_b.types);
    assert!(!snap_a.defs.is_empty());
    assert!(!snap_a.types.is_empty());

    for snapshot in snap_a.defs.values() {
        let lossy = String::from_utf8_lossy(&snapshot.cbor);
        assert!(!lossy.contains("checkout-alpha"), "{lossy}");
        assert!(!lossy.contains("checkout-beta"), "{lossy}");
        assert!(!lossy.contains("mirror"), "{lossy}");
    }

    assert_eq!(
        snap_a.types[&("App.Facade".into(), "Token".into())],
        snap_a.types[&("App.Sites.SiteA".into(), "Token".into())]
    );
    assert_eq!(
        snap_a.types[&("App.Facade".into(), "UserId".into())],
        snap_a.types[&("Lib.Ids".into(), "UserId".into())]
    );
}

#[test]
fn shuffled_records_and_bare_manifest_preserve_logical_origins() {
    let records = [
        ModuleRecord::source("App.Arg", None),
        ModuleRecord::source("Lib.Make", Some("token_lib".into())),
        ModuleRecord {
            name: "App.Sites.SiteA".into(),
            package: None,
            member_of: Some(StaticMember {
                parent: "App.Sites".into(),
                name: "SiteA".into(),
            }),
            capture: Some(StaticCapture {
                template: Some("Lib.Make".into()),
                definition_package: Some("token_lib".into()),
                ..StaticCapture::default()
            }),
            materialized_body: None,
            site_origin: SiteOrigin::Named,
        },
        ModuleRecord::source("App.Sites", None),
    ];
    let origins_fwd = PackageOrigins::new("acme/app")
        .expect("root")
        .with_dependency("token_lib", "token_lib@0.1.0")
        .expect("dep 1")
        .with_dependency("other_lib", "other_lib@0.2.0")
        .expect("dep 2");
    let origins_rev = PackageOrigins::new("acme/app")
        .expect("root")
        .with_dependency("other_lib", "other_lib@0.2.0")
        .expect("dep 2")
        .with_dependency("token_lib", "token_lib@0.1.0")
        .expect("dep 1");
    let shuffled = [&records[2], &records[0], &records[3], &records[1]];
    assert_eq!(
        extract_provenance(&records, &origins_fwd),
        extract_provenance(shuffled, &origins_rev)
    );

    let bare_files = [
        (
            "flick.toml",
            "schema-version = 1\n[project]\nkind = \"lib\"\n",
        ),
        (
            "src/App/Main.fl",
            "module App.Main exposing (x)\nx : Int\nlet x = 1\n",
        ),
    ];
    let (bare_project, bare_compilation) = compile_memory_project(
        "/checkout-without-package",
        &bare_files,
        &["src/App/Main.fl"],
    );
    assert!(
        bare_compilation
            .module_provenance_for_project(&bare_project, None)
            .is_none()
    );
    let explicit = PackageOrigins::new("workspace:explicit").expect("logical origin");
    assert!(
        bare_compilation
            .module_provenance(&explicit)
            .contains_key("App.Main")
    );
}

#[test]
fn two_nominal_wrappers_of_int_have_distinct_type_ids_and_checker_rejects_crossing() {
    let manifest = manifest_with_pkg("acme/ids");
    let defs = "module App.Ids exposing (UserId, OrderId, UserTag, OrderTag, PlainInt, user, order, user_tag, order_tag)\n\
                opaque type alias UserId = Int\n\
                opaque type alias OrderId = Int\n\
                type UserTag = UserTag Int\n\
                type OrderTag = OrderTag Int\n\
                type alias PlainInt = Int\n\
                user : UserId\nlet user = 7\n\
                order : OrderId\nlet order = 7\n\
                user_tag : UserTag\nlet user_tag = UserTag 7\n\
                order_tag : OrderTag\nlet order_tag = OrderTag 7\n";
    let ok_use = "module App.OkUse exposing (u, t)\n\
                  import App.Ids\n\
                  u : App.Ids.UserId\nlet u = App.Ids.user\n\
                  t : App.Ids.UserTag\nlet t = App.Ids.user_tag\n";

    let (project, compilation) = compile_memory_project(
        "/p",
        &[
            ("flick.toml", &manifest),
            ("src/App/Ids.fl", defs),
            ("src/App/OkUse.fl", ok_use),
        ],
        &["src/App/OkUse.fl"],
    );
    let provenance = compilation
        .module_provenance_for_project(&project, None)
        .expect("project provenance");

    let user_id = TypeId::from_export(
        find_export(&compilation, "App.Ids", Namespace::Type, "UserId"),
        &provenance,
    )
    .expect("UserId nominal TypeId");
    let order_id = TypeId::from_export(
        find_export(&compilation, "App.Ids", Namespace::Type, "OrderId"),
        &provenance,
    )
    .expect("OrderId nominal TypeId");
    let user_tag = TypeId::from_export(
        find_export(&compilation, "App.Ids", Namespace::Type, "UserTag"),
        &provenance,
    )
    .expect("UserTag nominal TypeId");
    let order_tag = TypeId::from_export(
        find_export(&compilation, "App.Ids", Namespace::Type, "OrderTag"),
        &provenance,
    )
    .expect("OrderTag nominal TypeId");

    assert_ne!(user_id, order_id);
    assert_ne!(user_id.to_cbor_bytes(), order_id.to_cbor_bytes());
    assert_ne!(user_id.digest(), order_id.digest());
    assert_ne!(user_id.type_hash(), order_id.type_hash());

    assert_ne!(user_tag, order_tag);
    assert_ne!(user_tag.to_cbor_bytes(), order_tag.to_cbor_bytes());
    assert_ne!(user_tag.digest(), order_tag.digest());
    assert_ne!(user_tag.type_hash(), order_tag.type_hash());

    let plain_export = find_export(&compilation, "App.Ids", Namespace::Type, "PlainInt");
    let plain_def = DefId::from_export(plain_export, &provenance).expect("PlainInt DefId");
    assert_eq!(plain_def.declaration(), Decl::Alias);
    assert!(TypeId::from_definition(plain_def).is_none());

    let bad_opaque = "module App.BadOpaque exposing (u)\n\
                      import App.Ids\n\
                      u : App.Ids.UserId\nlet u = App.Ids.order\n";
    let opaque_errors = check_memory_project_errors(
        "/p",
        &[
            ("flick.toml", &manifest),
            ("src/App/Ids.fl", defs),
            ("src/App/BadOpaque.fl", bad_opaque),
        ],
        &["src/App/BadOpaque.fl"],
    );
    assert_eq!(opaque_errors, [codes::T003]);

    let bad_adt = "module App.BadAdt exposing (t)\n\
                   import App.Ids\n\
                   t : App.Ids.UserTag\nlet t = App.Ids.order_tag\n";
    let adt_errors = check_memory_project_errors(
        "/p",
        &[
            ("flick.toml", &manifest),
            ("src/App/Ids.fl", defs),
            ("src/App/BadAdt.fl", bad_adt),
        ],
        &["src/App/BadAdt.fl"],
    );
    assert_eq!(adt_errors, [codes::T003]);
}
