mod codec;
mod expansion;
mod formatting;
mod relocation;

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};
use std::io::{self, ErrorKind};
use std::path::{Path, PathBuf};
use std::slice;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use flick_backend_support::EffectBridge;
use flick_ir::ItemKind;
use flick_plugin::{
    Arena, Block, CallSite, DeriveTarget, Diagnostic as PluginDiagnostic, PluginMetadata, Published,
};
use flick_test_meta::Meta;
use serde_json::Value as JsonValue;

use super::{
    BodyHash, ByteRange, CodeHash, DefId, ExpansionProvenance, InterfaceHash, MetadataError,
    ModuleId, ModuleIdentity, ModuleMetadataInput, NodePath, RemappedDebugLocations,
    RemappedExpansion, RemappedLocation, SourceLocation, SourceMetadata, SourceMetadataKey,
    SourcePosition, TextInputKind, TextObservation, canonical_body, closed_code,
};
use crate::build::{Backend, Extras, Settings, emit};
use crate::diagnostics::Severity;
use crate::iface::{self, Interface, Namespace};
use crate::implicit_packages::IMPLICIT_PACKAGES;
use crate::plugin::source::BlockSource;
use crate::plugin::{Expander, Failure, Native};
use crate::project::config::{Build, Config, Dependency, Kind, Source, TestConfig};
use crate::project::{Compilation, Host, Project, compile};
use crate::source::{FileId, SourceMap, Span};
use crate::types::Thresholds;

const _: () = {
    const fn assert_send_sync<T: Send + Sync + 'static>() {}
    assert_send_sync::<MetadataError>();
    assert_send_sync::<ByteRange>();
    assert_send_sync::<SourcePosition>();
    assert_send_sync::<SourceMetadataKey>();
    assert_send_sync::<SourceLocation>();
    assert_send_sync::<NodePath>();
    assert_send_sync::<TextInputKind>();
    assert_send_sync::<TextObservation>();
    assert_send_sync::<ExpansionProvenance>();
    assert_send_sync::<RemappedLocation>();
    assert_send_sync::<RemappedExpansion>();
    assert_send_sync::<RemappedDebugLocations>();
    assert_send_sync::<SourceMetadata>();
};

const LIBRARY_TOML: &str = "schema-version = 1\n\n[project]\nkind = \"lib\"\n";

const META_LIB: &str = r#"module Meta exposing (..)

import List
import Int

@derive
class CliForm a =
  help_text : Option a -> String
  parse_form : List String -> Result String a

flag_lookup : String -> List String -> Option String
let rec flag_lookup flag args =
  match List.head args with
    | Some a ->
      let rest = match List.tail args with | Some t -> t | None -> []
      if a == flag then List.head rest else flag_lookup flag rest
    | None -> None

flag_int : String -> List String -> Result String Int
let flag_int flag args =
  match flag_lookup flag args with
    | Some v ->
      match Int.parse v with
        | Some n -> Ok n
        | None -> Err ("bad int for " ++ flag)
    | None -> Err ("missing " ++ flag)

bind_res : Result String a -> (a -> Result String b) -> Result String b
let bind_res r f =
  match r with
    | Ok v -> f v
    | Err e -> Err e
"#;

pub(super) struct CountingMeta {
    inner: Native<Meta>,
    derives: AtomicUsize,
}

impl CountingMeta {
    fn new() -> Self {
        Self {
            inner: Native::new("meta", Meta),
            derives: AtomicUsize::new(0),
        }
    }

    pub(super) fn derive_count(&self) -> usize {
        self.derives.load(Ordering::Relaxed)
    }
}

impl Expander for CountingMeta {
    fn id(&self) -> &str {
        self.inner.id()
    }

    fn metadata(&self) -> Result<PluginMetadata, String> {
        self.inner.metadata()
    }

    fn collect(&self, blocks: &[Block], source: &mut BlockSource) -> Result<Vec<u8>, String> {
        self.inner.collect(blocks, source)
    }

    fn publish(&self, state: &[u8]) -> Result<Vec<Published>, String> {
        self.inner.publish(state)
    }

    fn expand(
        &self,
        block: &Block,
        state: &[u8],
        source: &mut BlockSource,
    ) -> Result<Arena, Failure> {
        self.inner.expand(block, state, source)
    }

    fn derive(
        &self,
        target: &DeriveTarget,
        class: &str,
        args: Option<&Block>,
        module: &[DeriveTarget],
        state: &[u8],
        source: &mut BlockSource,
    ) -> Result<Arena, Failure> {
        self.derives.fetch_add(1, Ordering::Relaxed);
        self.inner
            .derive(target, class, args, module, state, source)
    }

    fn check_calls(
        &self,
        calls: &[CallSite],
        state: &[u8],
    ) -> Result<Vec<PluginDiagnostic>, String> {
        self.inner.check_calls(calls, state)
    }

    fn project_facts(
        &self,
        facts: &flick_plugin::ModuleFacts,
    ) -> Result<Vec<flick_plugin::ProjectionFact>, String> {
        self.inner.project_facts(facts)
    }
}

pub(super) struct MemoryHost {
    files: RefCell<BTreeMap<PathBuf, String>>,
    plugins: BTreeMap<String, Arc<dyn Expander>>,
    store: RefCell<HashMap<Vec<u8>, Vec<u8>>>,
}

impl MemoryHost {
    pub(super) fn plain() -> Self {
        Self {
            files: RefCell::new(BTreeMap::new()),
            plugins: BTreeMap::new(),
            store: RefCell::new(HashMap::new()),
        }
    }

    pub(super) fn with_meta(checkout_root: &Path, main_source: &str) -> (Self, Arc<CountingMeta>) {
        let plugin = Arc::new(CountingMeta::new());
        let mut plugins: BTreeMap<String, Arc<dyn Expander>> = BTreeMap::new();
        plugins.insert("meta".into(), plugin.clone());
        let meta_root = checkout_root
            .parent()
            .expect("checkout root has parent")
            .join("meta");
        let host = Self {
            files: RefCell::new(BTreeMap::from([
                (
                    checkout_root.join("src/App/Main.fl"),
                    main_source.to_owned(),
                ),
                (meta_root.join("flick.toml"), LIBRARY_TOML.to_owned()),
                (meta_root.join("src/Meta.fl"), META_LIB.to_owned()),
            ])),
            plugins,
            store: RefCell::new(HashMap::new()),
        };
        (host, plugin)
    }

    pub(super) fn write(&self, path: PathBuf, text: &str) {
        self.files.borrow_mut().insert(path, text.to_owned());
    }
}

impl Host for MemoryHost {
    // its library names modules of `std`, which its manifest does not declare
    fn packages(&self) -> Option<&'static [&'static str]> {
        Some(IMPLICIT_PACKAGES)
    }

    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        self.files
            .borrow()
            .get(path)
            .map(|text| text.clone().into_bytes())
            .ok_or_else(|| ErrorKind::NotFound.into())
    }

    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }

    fn plugin(&self, package: &str, _: Option<&Path>) -> Result<Arc<dyn Expander>, String> {
        self.plugins
            .get(package)
            .cloned()
            .ok_or_else(|| format!("no plugin `{package}`"))
    }

    fn cached(&self, key: &[u8]) -> Option<Vec<u8>> {
        self.store.borrow().get(key).cloned()
    }

    fn save(&self, key: &[u8], value: &[u8]) {
        self.store.borrow_mut().insert(key.to_vec(), value.to_vec());
    }
}

pub(super) fn project_at(root: &Path, sources: &mut SourceMap, deps: &[&str]) -> Project {
    Project {
        root: root.to_path_buf(),
        config_file: sources.add(root.join("flick.toml").display().to_string(), ""),
        workspace: None,
        config: Config {
            kind: Kind::Lib,
            source_dir: "src".into(),
            test_dir: "test".into(),
            proof_dir: "proofs".into(),
            entries: Vec::new(),
            dependencies: deps
                .iter()
                .map(|name| Dependency {
                    name: (*name).into(),
                    source: Source::Path(format!("../{name}")),
                    span: Span::new(FileId::default(), 0, 0),
                })
                .collect(),
            target_dependencies: Vec::new(),
            package: None,
            host: None,
            build: Build::default(),
            targets: BTreeMap::new(),
            memory: BTreeMap::new(),
            sql_dialect: Default::default(),
            allow: Vec::new(),
            max_params_by_function: Vec::new(),
            std_prelude: true,
            no_let_assert: false,
            unused_proof_premises: false,
            thresholds: Thresholds::default(),
            plugins: BTreeMap::new(),
            tools: BTreeMap::new(),
            test: TestConfig::default(),
        },
    }
}

pub(super) fn app_origins() -> BTreeMap<String, String> {
    BTreeMap::from([
        ("Prelude".to_owned(), "std".to_owned()),
        ("App.Main".to_owned(), "workspace:app".to_owned()),
    ])
}

pub(super) fn app_provenance() -> BTreeMap<String, ModuleIdentity> {
    BTreeMap::from([(
        "App.Main".to_owned(),
        ModuleIdentity::Source(ModuleId {
            package: "workspace:app".into(),
            name: "App.Main".into(),
        }),
    )])
}

pub(super) fn semantic_interface_hash(interface: &Interface) -> InterfaceHash {
    let fp = iface::fingerprint(interface).expect("metadata-free interface fingerprint");
    InterfaceHash::from_payload(fp.as_bytes())
}

pub(super) fn def_id_of(
    interface: &Interface,
    provenance: &BTreeMap<String, ModuleIdentity>,
    namespace: Namespace,
    name: &str,
) -> DefId {
    let export = interface
        .find(namespace, name)
        .expect("expected exported declaration");
    DefId::from_export(export, provenance).expect("valid DefId")
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct DecodedMapping {
    pub(super) gen_line: u32,
    pub(super) gen_col: u32,
    pub(super) source: String,
    pub(super) src_line: u32,
    pub(super) src_col: u32,
}

fn decode_vlq_segment(segment: &str) -> Vec<i64> {
    const DIGITS: &str = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut values = Vec::new();
    let mut value = 0_i64;
    let mut shift = 0_u32;
    for ch in segment.chars() {
        let digit = i64::try_from(DIGITS.find(ch).expect("valid base64 VLQ digit"))
            .expect("digit fits in i64");
        value |= (digit & 31) << shift;
        if digit & 32 == 0 {
            let signed = if value & 1 == 1 {
                -(value >> 1)
            } else {
                value >> 1
            };
            values.push(signed);
            value = 0;
            shift = 0;
        } else {
            shift += 5;
        }
    }
    values
}

pub(super) fn decode_source_map(map_json: &str) -> Vec<DecodedMapping> {
    let parsed: JsonValue = serde_json::from_str(map_json).expect("valid source map JSON");
    assert_eq!(parsed["version"].as_u64(), Some(3));
    let sources: Vec<String> = parsed["sources"]
        .as_array()
        .expect("sources array")
        .iter()
        .map(|s| s.as_str().expect("source string").to_owned())
        .collect();
    let mappings_str = parsed["mappings"].as_str().expect("mappings string");

    let mut out = Vec::new();
    let (mut prev_src, mut prev_src_line, mut prev_src_col) = (0_i64, 0_i64, 0_i64);
    for (gen_line_idx, line) in mappings_str.split(';').enumerate() {
        let mut prev_gen_col = 0_i64;
        for segment in line.split(',').filter(|s| !s.is_empty()) {
            let fields = decode_vlq_segment(segment);
            assert!(
                fields.len() >= 4,
                "expected at least 4 VLQ fields in `{segment}`"
            );
            prev_gen_col += fields[0];
            prev_src += fields[1];
            prev_src_line += fields[2];
            prev_src_col += fields[3];
            out.push(DecodedMapping {
                gen_line: u32::try_from(gen_line_idx).expect("gen line fits u32"),
                gen_col: u32::try_from(prev_gen_col).expect("gen col fits u32"),
                source: sources[usize::try_from(prev_src).expect("valid source index")].clone(),
                src_line: u32::try_from(prev_src_line).expect("src line fits u32"),
                src_col: u32::try_from(prev_src_col).expect("src col fits u32"),
            });
        }
    }
    out
}

pub(super) fn emit_js_with_source_map_into(
    compilation: &Compilation,
    sources: &SourceMap,
    checkout_root: &Path,
    out_dir: &Path,
    module_file: FileId,
    source_map_ref: &str,
) -> (String, String) {
    let source_path_str = source_map_ref.to_owned();
    let source_path = move |file: FileId| {
        if file == module_file {
            source_path_str.clone()
        } else {
            sources.get(file).path.clone()
        }
    };
    let src_dir = checkout_root.join("src");
    let source_dir = move |_: &str| Some(src_dir.clone());
    let settings = Settings {
        package: Some("app"),
        entries: &[],
        typescript: false,
        release: false,
        extras: Extras::default(),
        source_path: &source_path,
        source_dir: &source_dir,
        out_dir,
        root: Some(checkout_root),
        backend: Backend::Rt,
        effect_bridge: EffectBridge::Absent,
        ui: None,
        runners: &[],
        environment: None,
    };
    let (artifacts, diags) = emit(compilation, sources, &settings);
    assert!(diags.is_empty(), "JS emit diagnostics: {diags:?}");
    let js = artifacts
        .iter()
        .find(|a| a.path == "App/Main.js")
        .expect("emitted App/Main.js")
        .contents
        .clone();
    let map = artifacts
        .iter()
        .find(|a| a.path == "App/Main.js.map")
        .expect("emitted App/Main.js.map")
        .contents
        .clone();
    (js, map)
}

pub(super) fn emit_js_with_source_map(
    compilation: &Compilation,
    sources: &SourceMap,
    checkout_root: &Path,
    module_file: FileId,
    source_map_ref: &str,
) -> (String, String) {
    emit_js_with_source_map_into(
        compilation,
        sources,
        checkout_root,
        &checkout_root.join("dist"),
        module_file,
        source_map_ref,
    )
}

pub(super) struct CompiledSnapshot {
    pub(super) sources: SourceMap,
    pub(super) compilation: Compilation,
    pub(super) file: FileId,
    pub(super) def_id: DefId,
    pub(super) body_hash: BodyHash,
    pub(super) body_bytes: Vec<u8>,
    pub(super) code_hash: CodeHash,
    pub(super) iface_hash: InterfaceHash,
    pub(super) metadata: SourceMetadata,
}

pub(super) fn compile_snapshot(
    checkout_root: &Path,
    source_text: &str,
    with_meta_plugin: bool,
    target_value: &str,
) -> CompiledSnapshot {
    let file_path = checkout_root.join("src/App/Main.fl");
    let (host, deps): (MemoryHost, &[&str]) = if with_meta_plugin {
        let (h, _) = MemoryHost::with_meta(checkout_root, source_text);
        (h, &["meta"])
    } else {
        let h = MemoryHost::plain();
        h.write(file_path.clone(), source_text);
        (h, &[])
    };
    let mut sources = SourceMap::default();
    let project = project_at(checkout_root, &mut sources, deps);
    let (diags, compilation) = compile(
        &host,
        &mut sources,
        Some(&project),
        slice::from_ref(&file_path),
    );
    assert!(
        diags.iter().all(|d| d.severity != Severity::Error),
        "unexpected errors: {diags:?}"
    );
    let compiled = compilation
        .modules
        .iter()
        .find(|m| m.name == "App.Main")
        .expect("compiled App.Main");
    let origins = app_origins();
    let provenance = app_provenance();
    let item = compiled
        .ir
        .items
        .iter()
        .find(|item| matches!(&item.kind, ItemKind::Value { name, .. } if name == target_value))
        .expect("compiled target value");
    let canonical = canonical_body(item, &origins).expect("canonical body");
    let code_hash = closed_code(&[(*compiled.ir).clone()], &origins)
        .into_iter()
        .find(|(id, _)| id.name == target_value)
        .expect("closed value")
        .1
        .group;
    let iface_hash = semantic_interface_hash(&compiled.interface);
    let def_id = def_id_of(
        &compiled.interface,
        &provenance,
        Namespace::Value,
        target_value,
    );
    let source_file = sources.get(compiled.file);
    let key = SourceMetadataKey::from_checkout_path(
        checkout_root,
        &file_path,
        source_file.text.as_bytes(),
    )
    .expect("valid relative checkout key");
    let text_observations = if with_meta_plugin {
        vec![
            TextObservation::observing_comments(
                "meta",
                "App.Main.User::Meta.CliForm",
                compiled.interface.docs.get("User").cloned(),
            )
            .expect("comment observation"),
        ]
    } else {
        Vec::new()
    };
    let file = compiled.file;
    let metadata = SourceMetadata::extract(ModuleMetadataInput {
        key,
        file,
        source_file,
        module: &compiled.ir,
        interface: &compiled.interface,
        provenance: &provenance,
        expansion: compiled.expansion.as_deref(),
        text_observations,
    })
    .expect("extracted SourceMetadata");
    CompiledSnapshot {
        sources,
        compilation,
        file,
        def_id,
        body_hash: canonical.hash(),
        body_bytes: canonical.bytes().to_vec(),
        code_hash,
        iface_hash,
        metadata,
    }
}
