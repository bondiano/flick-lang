//! Shared Flick-source-to-`.fvm` compilation helpers for `embed_rust` tests.
#![allow(dead_code)]

use std::collections::BTreeMap;
use std::io;
use std::path::{Path, PathBuf};

use flick_core::diagnostics::{Diagnostic, Severity};
use flick_core::iface::{Decl, Interface, Namespace};
use flick_core::ir::memory::Name;
use flick_core::project::{self, TargetOverride};
use flick_core::repl::lower_compilation;
use flick_core::source::SourceMap;
use flick_vm::image::{VmImage, build_static_image};

struct MemHost {
    files: BTreeMap<PathBuf, String>,
}

impl project::Host for MemHost {
    fn read(&self, p: &Path) -> io::Result<Vec<u8>> {
        self.files
            .get(p)
            .map(|s| s.as_bytes().to_vec())
            .ok_or_else(|| io::ErrorKind::NotFound.into())
    }

    fn display(&self, p: &Path) -> String {
        p.display().to_string()
    }
}

/// Checks one or more virtual Flick modules for the target `vm`.
pub fn check_modules(files: &[(&str, &str)]) -> (Vec<Diagnostic>, project::Compilation) {
    let mut map = BTreeMap::new();
    let mut roots = Vec::with_capacity(files.len());
    for &(path, src) in files {
        let p = PathBuf::from(path);
        map.insert(p.clone(), src.to_owned());
        roots.push(p);
    }
    let host = MemHost { files: map };
    let target = TargetOverride {
        target: Some("vm".to_owned()),
        ..TargetOverride::default()
    };
    let mut sources = SourceMap::default();
    let (diagnostics, compilation, _) = project::compile_for(
        &host,
        &mut sources,
        None,
        &roots,
        None,
        Some(&target),
        None,
    );
    (diagnostics, compilation)
}

/// Compiles one or more virtual Flick modules into a standalone `.fvm` image
/// using the exact library lowering path as `flick build --target vm`.
pub fn compile_library_image(files: &[(&str, &str)]) -> VmImage {
    let (diags, comp) = check_modules(files);
    assert!(
        diags.iter().all(|d| d.severity != Severity::Error),
        "compile failed: {diags:?}"
    );
    let mut lowered_roots = Vec::new();
    for module in &comp.modules {
        for export in &module.interface.exports {
            if export.entity.namespace == Namespace::Value
                && export.entity.module == module.name
                && matches!(export.decl, Decl::Let)
            {
                lowered_roots.push(Name::new(&module.name, &export.entity.name));
            }
        }
    }
    let lowered = lower_compilation(&comp, &lowered_roots, false).expect("lower compilation");
    let interfaces: Vec<Interface> = comp.modules.iter().map(|m| m.interface.clone()).collect();
    let declarations: Vec<&Interface> = comp
        .modules
        .iter()
        .map(|m| m.declarations.as_ref())
        .collect();
    build_static_image(lowered.program, interfaces, None, lowered.root)
        .and_then(|img| img.with_declaration_foreign_schemes(&declarations))
        .expect("build static image")
}

/// Compiles a single Flick module into encoded `.fvm` bytes.
pub fn compile_module_bytes(path: &str, src: &str) -> Vec<u8> {
    compile_library_image(&[(path, src)])
        .encode()
        .expect("encode .fvm image")
}
