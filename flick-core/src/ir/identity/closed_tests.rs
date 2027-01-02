//! Comprehensive tests for deterministic runtime SCC addressing (CACI-01.10 / Issue #1428).

mod decoupling;
mod invariance;
mod propagation;
mod sidecar_integration;

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::io::{self, ErrorKind};
use std::path::{Path, PathBuf};

use flick_ir::Program;

use super::{
    BodyHash, ClosedCode, CodeGraphNode, CodeGroup, CodeGroupMember, CodeHash, CodeMemberId,
    CodeRef, CodeTarget, DecodeLimits, LocalCodeDigest, PackageOrigins, SemanticSidecar, ValueId,
    close_modules, close_program_with_sidecar,
};
use crate::diagnostics::Severity;
use crate::implicit_packages::IMPLICIT_PACKAGES;
use crate::ir::tests::lower_text;
use crate::project::config::{Build, Config, Kind, TestConfig};
use crate::project::{Compilation, Host, Project, SidecarOptions, compile};
use crate::source::SourceMap;
use crate::types::Thresholds;

const _: () = {
    const fn assert_send_sync<T: Send + Sync + 'static>() {}
    assert_send_sync::<ValueId>();
    assert_send_sync::<CodeMemberId>();
    assert_send_sync::<CodeRef>();
    assert_send_sync::<LocalCodeDigest>();
    assert_send_sync::<CodeTarget>();
    assert_send_sync::<CodeGroupMember>();
    assert_send_sync::<CodeGroup>();
    assert_send_sync::<CodeGraphNode>();
    assert_send_sync::<ClosedCode>();
};

pub(super) struct MemoryHost {
    files: BTreeMap<PathBuf, String>,
}

impl MemoryHost {
    pub(super) fn new(root: &Path, entries: &[(&str, &str)]) -> Self {
        let files = entries
            .iter()
            .map(|(rel, content)| (root.join(rel), (*content).to_owned()))
            .collect();
        Self { files }
    }
}

impl Host for MemoryHost {
    fn packages(&self) -> Option<&'static [&'static str]> {
        Some(IMPLICIT_PACKAGES)
    }

    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        self.files
            .get(path)
            .map(|text| text.as_bytes().to_vec())
            .ok_or_else(|| ErrorKind::NotFound.into())
    }

    fn display(&self, path: &Path) -> String {
        path.display().to_string()
    }
}

pub(super) fn project_at(root: &Path, sources: &mut SourceMap) -> Project {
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
            dependencies: Vec::new(),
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

pub(super) fn compile_fixture(
    root: &Path,
    files: &[(&str, &str)],
    entry_paths: &[&str],
) -> (SourceMap, Compilation) {
    let host = MemoryHost::new(root, files);
    let mut sources = SourceMap::default();
    let project = project_at(root, &mut sources);
    let roots: Vec<PathBuf> = entry_paths.iter().map(|rel| root.join(rel)).collect();
    let (diagnostics, compilation) = compile(&host, &mut sources, Some(&project), &roots);
    let errors: Vec<_> = diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(errors.is_empty(), "unexpected compile errors: {errors:#?}");
    (sources, compilation)
}

pub(in crate::ir) fn materialize_fixture(
    root: &Path,
    package: &str,
    files: &[(&str, &str)],
    entry_paths: &[&str],
) -> (SourceMap, Compilation, Program, SemanticSidecar) {
    let (sources, compilation) = compile_fixture(root, files, entry_paths);
    let origins = PackageOrigins::new(package)
        .expect("valid logical package")
        .with_builtins();
    let options = SidecarOptions::new().with_checkout_root(root);
    let (program, sidecar) = compilation
        .materialize_program_with_sidecar("flick test", &sources, &origins, &options)
        .expect("sidecar materialization must succeed");
    (sources, compilation, program, sidecar)
}

pub(super) fn close_single_module(module_name: &str, origin: &str, source: &str) -> ClosedCode {
    let module = lower_text(module_name, source).expect("checked test module");
    let origins = BTreeMap::from([
        ("Prelude".to_owned(), "std".to_owned()),
        (module_name.to_owned(), origin.to_owned()),
    ]);
    let provenance =
        super::provenance_from_origins(&origins).expect("valid module provenance from origins");
    close_modules(&[module], &provenance)
}

pub(super) fn synthetic_body_digest(seed: u8) -> LocalCodeDigest {
    let mut wire = [0_u8; 36];
    wire[..4].copy_from_slice(&[1, 1, BodyHash::DOMAIN_TAG, 1]);
    wire[4..].fill(seed);
    LocalCodeDigest::Body(BodyHash::from_wire(&wire).expect("valid synthetic BodyHash"))
}

pub(super) fn synthetic_code_hash(seed: u8) -> CodeHash {
    let mut wire = [0_u8; 36];
    wire[..4].copy_from_slice(&[1, 1, CodeHash::DOMAIN_TAG, 1]);
    wire[4..].fill(seed);
    CodeHash::from_wire(&wire).expect("valid synthetic CodeHash")
}

pub(super) fn assert_all_groups_round_trip(closed: &ClosedCode) {
    for group in closed.groups() {
        let decoded = CodeGroup::decode(group.bytes(), DecodeLimits::DEFAULT)
            .expect("closed group bytes must decode under strict D04 CBOR");
        assert_eq!(decoded, *group, "CodeGroup must round-trip identically");
        assert_eq!(decoded.hash(), group.hash());
        for (slot, member) in group.members().iter().enumerate() {
            let expected = CodeRef {
                group: group.hash(),
                member: u32::try_from(slot).expect("slot fits u32"),
            };
            assert_eq!(closed.get(&member.id), Some(expected));
            assert_eq!(group.code_ref(&member.id), Some(expected));
        }
    }
}

#[test]
fn published_v1_vectors_decode_and_match_sidecar_closure() {
    let root = Path::new("/workspace/vectors");
    let src = "module Vectors exposing (answer)\nanswer : Int\nlet answer = 7\n";
    let (_, compilation, program, sidecar) = materialize_fixture(
        root,
        "workspace:vectors",
        &[("src/Vectors.fl", src)],
        &["src/Vectors.fl"],
    );
    let origins = PackageOrigins::new("workspace:vectors")
        .expect("origin")
        .with_builtins();
    let closed_from_sidecar =
        close_program_with_sidecar(&program, &sidecar).expect("sidecar closure");
    let closed_from_comp = compilation
        .close_code_groups(&origins)
        .expect("compilation closure");
    assert_eq!(closed_from_sidecar, closed_from_comp);
    assert_all_groups_round_trip(&closed_from_sidecar);

    let answer_id = CodeMemberId::value("workspace:vectors", "Vectors", "answer");
    let code_ref = closed_from_sidecar.get(&answer_id).expect("closed answer");
    assert_eq!(code_ref.member, 0);
    let group = closed_from_sidecar
        .group(code_ref.group)
        .expect("answer group");
    let decoded = CodeGroup::decode(group.bytes(), DecodeLimits::DEFAULT).expect("decode v1 group");
    assert_eq!(decoded.members().len(), 1);
    assert!(decoded.members()[0].targets.is_empty());

    let expected_hex = "12bfdeab220a6f3f66d13c1e2a8b2251f3e7122e3f70128f27e51690a2475d95";
    let mut actual_hex = String::with_capacity(64);
    for byte in group.hash().as_bytes() {
        write!(actual_hex, "{byte:02x}").expect("write hex");
    }
    assert_eq!(actual_hex, expected_hex);
}
