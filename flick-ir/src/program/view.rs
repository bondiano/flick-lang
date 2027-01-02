//! Borrowed program views that validate and serialize without deep-cloning
//! modules or mutating their spans.

use std::collections::BTreeMap;

use serde::Serialize;
use serde::ser::SerializeStruct;

use super::ModuleRef;
use crate::span::FileMapGuard;
use crate::ty::wire::{EncodeGuard, collect_table};
use crate::{
    Exports, FileMap, Initialization, InlineCode, Item, Label, LangItem, Module, Program, TypeDecl,
};

/// One module inside a [`ProgramView`], with its `builtin` marker and a
/// per-module [`FileMap`] that remaps spans on read and serialization without
/// cloning or mutating `module`.
#[derive(Debug, Clone)]
pub struct ModuleView<'a> {
    pub module: ModuleRef<'a>,
    pub builtin: bool,
    pub files: FileMap,
}

#[derive(Serialize)]
#[serde(rename = "Module")]
struct ModuleWire<'a> {
    name: &'a str,
    items: &'a [Item],
    #[serde(skip_serializing_if = "<[TypeDecl]>::is_empty")]
    types: &'a [TypeDecl],
    #[serde(skip_serializing_if = "<[InlineCode]>::is_empty")]
    preambles: &'a [InlineCode],
    labels: &'a BTreeMap<String, Label>,
    #[serde(skip_serializing_if = "Initialization::is_empty")]
    initialization: &'a Initialization,
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    records: &'a BTreeMap<String, Vec<String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    package: &'a Option<String>,
    #[serde(skip_serializing_if = "Exports::is_empty")]
    exports: &'a Exports,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    builtin: bool,
}

impl Serialize for ModuleView<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        // Destructure so adding a field to `Module` fails compilation here.
        let Module {
            name,
            items,
            types,
            preambles,
            labels,
            initialization,
            records,
            package,
            exports,
            builtin: _,
        } = self.module.read();
        let wire = ModuleWire {
            name,
            items,
            types,
            preambles,
            labels,
            initialization,
            records,
            package,
            exports,
            builtin: self.builtin,
        };
        let _guard = FileMapGuard::enter(&self.files);
        wire.serialize(serializer)
    }
}

/// A part of a module, with the files of its spans numbered by `files`.
#[derive(Debug, Clone, Copy)]
pub struct InFiles<'a, T: ?Sized> {
    pub part: &'a T,
    pub files: &'a FileMap,
}

impl<T: Serialize + ?Sized> Serialize for InFiles<'_, T> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let _guard = FileMapGuard::enter(self.files);
        self.part.serialize(serializer)
    }
}

/// A borrowed view of a [`Program`] that produces wire-identical JSON and CBOR
/// without deep-cloning modules or mutating their spans.
#[derive(Debug, Clone)]
pub struct ProgramView<'a> {
    pub ir_version: String,
    pub compiler: String,
    pub files: Vec<String>,
    pub modules: Vec<ModuleView<'a>>,
    pub lang: Vec<LangItem>,
}

impl Serialize for ProgramView<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let (table, ids) = collect_table(self.modules.iter().map(|m| m.module.read()));
        let len = if table.is_empty() { 5 } else { 6 };
        let mut state = serializer.serialize_struct("Program", len)?;
        state.serialize_field("ir_version", &self.ir_version)?;
        state.serialize_field("compiler", &self.compiler)?;
        state.serialize_field("files", &self.files)?;
        if !table.is_empty() {
            state.serialize_field("types", &table)?;
        }
        let guard = (!table.is_empty()).then(|| EncodeGuard::enter(ids));
        state.serialize_field("modules", &self.modules)?;
        drop(guard);
        state.serialize_field("lang", &self.lang)?;
        state.end()
    }
}

impl Program {
    /// Borrows this program as a [`ProgramView`] with identity span mappings.
    #[must_use]
    pub fn as_view(&self) -> ProgramView<'_> {
        ProgramView {
            ir_version: self.ir_version.clone(),
            compiler: self.compiler.clone(),
            files: self.files.clone(),
            modules: self
                .modules
                .iter()
                .map(|module| ModuleView {
                    module: module.into(),
                    builtin: module.builtin,
                    files: FileMap::Identity,
                })
                .collect(),
            lang: self.lang.clone(),
        }
    }
}

impl ProgramView<'_> {
    #[cfg(feature = "json")]
    #[must_use]
    pub fn to_json(&self) -> String {
        serde_json::to_string(self).expect("the IR serializes")
    }

    #[cfg(feature = "cbor")]
    #[must_use]
    pub fn to_cbor(&self) -> Vec<u8> {
        let mut out = Vec::new();
        ciborium::into_writer(self, &mut out).expect("the IR serializes");
        out
    }

    /// Materializes an owned [`Program`] with remapped spans and `builtin` flags.
    #[must_use]
    pub fn to_owned_program(&self) -> Program {
        let modules = self
            .modules
            .iter()
            .map(|view| {
                let mut module = view.module.read().clone();
                if !matches!(view.files, FileMap::Identity) {
                    module.each_span_mut(&mut |span| span.file = view.files.map(span.file));
                }
                module.builtin = view.builtin;
                module
            })
            .collect();
        Program {
            ir_version: self.ir_version.clone(),
            compiler: self.compiler.clone(),
            files: self.files.clone(),
            modules,
            lang: self.lang.clone(),
        }
    }
}
