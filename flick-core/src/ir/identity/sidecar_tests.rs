//! Unit and integration tests for versioned [`SemanticSidecar`] (Q2 / CACI-01.9).

mod erasure;
mod measurements;
mod quantified;
mod round_trip;
mod validation;

use std::collections::BTreeMap;
use std::io::{self, ErrorKind};
use std::path::{Path, PathBuf};

use flick_ir::Program;

use super::{
    BodiesProjection, BodyEntry, CanonicalContractBytes, ContractVisibility, ContractsProjection,
    DeclarationContract, EvidenceProjection, EvidenceSite, EvidenceSiteKind, ExprRoot,
    InstanceContract, InstanceEvidenceEntry, InstanceEvidenceKind, ItemRef, MetadataProjection,
    ModuleContracts, ModuleMetadataEntry, NodeRef, PackageOrigins, SemanticSidecar, SidecarError,
    SupportTypeContract, TypeDeclRef,
};
use crate::diagnostics::{Code, Severity};
use crate::implicit_packages::IMPLICIT_PACKAGES;
use crate::project::config::{Build, Config, Kind, TestConfig};
use crate::project::{Compilation, Host, Project, SidecarOptions, check, compile};
use crate::source::SourceMap;
use crate::types::Thresholds;

const _: () = {
    const fn assert_send_sync<T: Send + Sync + 'static>() {}
    assert_send_sync::<SidecarError>();
    assert_send_sync::<ItemRef>();
    assert_send_sync::<TypeDeclRef>();
    assert_send_sync::<ExprRoot>();
    assert_send_sync::<NodeRef>();
    assert_send_sync::<ContractVisibility>();
    assert_send_sync::<CanonicalContractBytes>();
    assert_send_sync::<DeclarationContract>();
    assert_send_sync::<SupportTypeContract>();
    assert_send_sync::<InstanceContract>();
    assert_send_sync::<ModuleContracts>();
    assert_send_sync::<ContractsProjection>();
    assert_send_sync::<EvidenceSiteKind>();
    assert_send_sync::<EvidenceSite>();
    assert_send_sync::<InstanceEvidenceKind>();
    assert_send_sync::<InstanceEvidenceEntry>();
    assert_send_sync::<EvidenceProjection>();
    assert_send_sync::<BodyEntry>();
    assert_send_sync::<BodiesProjection>();
    assert_send_sync::<ModuleMetadataEntry>();
    assert_send_sync::<MetadataProjection>();
    assert_send_sync::<SemanticSidecar>();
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

pub(super) fn check_fixture_errors(
    root: &Path,
    files: &[(&str, &str)],
    entry_paths: &[&str],
) -> Vec<Code> {
    let host = MemoryHost::new(root, files);
    let mut sources = SourceMap::default();
    let project = project_at(root, &mut sources);
    let roots: Vec<PathBuf> = entry_paths.iter().map(|rel| root.join(rel)).collect();
    check(&host, &mut sources, Some(&project), &roots)
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| d.code)
        .collect()
}

pub(super) fn materialize_fixture(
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
