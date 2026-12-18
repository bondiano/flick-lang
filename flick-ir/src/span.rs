//! Places in source files.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::ops;

use serde::{Deserialize, Serialize, Serializer};

/// A source file of one compilation, by its index in the compiler's list.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash, PartialOrd, Ord, Deserialize)]
pub struct FileId(u32);

impl FileId {
    pub fn new(index: u32) -> Self {
        FileId(index)
    }

    pub fn index(self) -> u32 {
        self.0
    }
}

impl Serialize for FileId {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mapped = remap_active(*self);
        serializer.serialize_newtype_struct("FileId", &mapped.0)
    }
}

/// Half-open UTF-8 byte range `start..end` in one file.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Span {
    pub file: FileId,
    pub start: u32,
    pub end: u32,
}

impl Span {
    pub fn new(file: FileId, start: u32, end: u32) -> Self {
        debug_assert!(start <= end);
        Span { file, start, end }
    }

    pub fn range(self) -> ops::Range<usize> {
        self.start as usize..self.end as usize
    }
}

/// Remaps a module's source [`FileId`]s to indices in a [`Program`](crate::Program)'s
/// `files` table without mutating or cloning the underlying [`Module`](crate::Module).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub enum FileMap {
    /// Spans already index `Program.files` directly.
    #[default]
    Identity,
    /// Every span in the module maps to one file index in `Program.files`.
    Constant(FileId),
    /// Per-file mapping from original `FileId` to `Program.files` index.
    Map(BTreeMap<FileId, FileId>),
}

impl FileMap {
    #[inline]
    #[must_use]
    pub fn map(&self, file: FileId) -> FileId {
        match self {
            Self::Identity => file,
            Self::Constant(target) => *target,
            Self::Map(table) => table.get(&file).copied().unwrap_or(file),
        }
    }

    #[inline]
    #[must_use]
    pub fn map_span(&self, span: Span) -> Span {
        Span {
            file: self.map(span.file),
            start: span.start,
            end: span.end,
        }
    }
}

thread_local! {
    static ACTIVE_CONST_FILE: Cell<Option<u32>> = const { Cell::new(None) };
    static ACTIVE_HAS_MAP: Cell<bool> = const { Cell::new(false) };
    static ACTIVE_FILE_MAP: RefCell<Option<BTreeMap<FileId, FileId>>> = const { RefCell::new(None) };
}

#[inline]
fn remap_active(file: FileId) -> FileId {
    if let Some(target) = ACTIVE_CONST_FILE.with(Cell::get) {
        return FileId(target);
    }
    if !ACTIVE_HAS_MAP.with(Cell::get) {
        return file;
    }
    ACTIVE_FILE_MAP.with(|cell| {
        cell.borrow()
            .as_ref()
            .and_then(|table| table.get(&file).copied())
            .unwrap_or(file)
    })
}

/// RAII guard installing a [`FileMap`] for [`FileId::serialize`] on the current thread.
pub(crate) struct FileMapGuard {
    constant: Option<u32>,
    has_map: bool,
    map: Option<BTreeMap<FileId, FileId>>,
}

impl FileMapGuard {
    pub(crate) fn enter(map: &FileMap) -> Self {
        let constant = ACTIVE_CONST_FILE.with(|c| {
            let next = match map {
                FileMap::Constant(target) => Some(target.0),
                FileMap::Identity | FileMap::Map(_) => None,
            };
            c.replace(next)
        });
        let (has_map, prev_map) = match map {
            FileMap::Map(table) => {
                let prev_has = ACTIVE_HAS_MAP.with(|c| c.replace(true));
                let prev = ACTIVE_FILE_MAP.with(|c| c.borrow_mut().replace(table.clone()));
                (prev_has, prev)
            }
            FileMap::Identity | FileMap::Constant(_) => {
                let prev_has = ACTIVE_HAS_MAP.with(|c| c.replace(false));
                let prev = if prev_has {
                    ACTIVE_FILE_MAP.with(|c| c.borrow_mut().take())
                } else {
                    None
                };
                (prev_has, prev)
            }
        };
        Self {
            constant,
            has_map,
            map: prev_map,
        }
    }
}

impl Drop for FileMapGuard {
    fn drop(&mut self) {
        ACTIVE_CONST_FILE.with(|c| c.set(self.constant));
        ACTIVE_HAS_MAP.with(|c| c.set(self.has_map));
        if self.has_map || self.map.is_some() {
            ACTIVE_FILE_MAP.with(|c| {
                *c.borrow_mut() = self.map.take();
            });
        } else {
            ACTIVE_FILE_MAP.with(|c| {
                let mut guard = c.borrow_mut();
                if guard.is_some() {
                    *guard = None;
                }
            });
        }
    }
}
