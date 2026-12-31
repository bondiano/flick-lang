//! The functions of a prepared program. Code that comes from a file can stay
//! there until a run first calls it.

use std::borrow::Cow;
use std::fmt;
use std::ops::{Index, IndexMut};
use std::panic::{RefUnwindSafe, UnwindSafe};
use std::slice;
use std::sync::{Arc, OnceLock};

use flick_core::ir::memory::MemorySpan;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::block_table::compute_block_lengths;
use super::opcode::{CompiledFunction, FunctionDebug, Instr};
use super::verify_bytecode_opt::function_return_arity;
pub use super::verify_bytecode_opt::returned_values;

/// The registers of a function.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Signature {
    pub params: Vec<usize>,
    pub slots: usize,
}

/// The instructions of a function with their places in the source.
pub type Body = (Vec<Instr>, Vec<Option<MemorySpan>>);

/// Where the bodies of functions are that are not in memory.
pub trait Shelf: fmt::Debug + Send + Sync + UnwindSafe + RefUnwindSafe {
    /// The body of function `code`, the same each time. When that body is gone,
    /// it is one of [`Instr::MatchFail`] alone, and [`Self::lost`] says why.
    fn read(&self, code: usize) -> Body;

    /// Why a body that was asked for is gone.
    fn lost(&self) -> Option<&'static str>;
}

impl CompiledFunction {
    pub(super) fn new(signature: Signature, (instructions, spans): Body) -> Self {
        Self {
            params: signature.params,
            slots: signature.slots,
            block_len: compute_block_lengths(&instructions),
            instructions,
            spans,
            reserve: None,
            debug: FunctionDebug::default(),
        }
    }
}

#[derive(Debug, Clone)]
enum Slot {
    Here(CompiledFunction),
    Shelved(Box<Shelved>),
}

#[derive(Debug, Clone)]
struct Shelved {
    signature: Signature,
    /// How many values it returns.
    returns: usize,
    read: OnceLock<CompiledFunction>,
    shelf: Arc<dyn Shelf>,
    code: usize,
}

impl Shelved {
    fn read(&self) -> CompiledFunction {
        CompiledFunction::new(self.signature.clone(), self.shelf.read(self.code))
    }
}

impl Slot {
    #[inline]
    fn get(&self) -> &CompiledFunction {
        match self {
            Self::Here(function) => function,
            Self::Shelved(it) => it.read.get_or_init(|| it.read()),
        }
    }

    fn get_mut(&mut self) -> &mut CompiledFunction {
        if let Self::Shelved(it) = self {
            let function = it.read.take().unwrap_or_else(|| it.read());
            *self = Self::Here(function);
        }
        match self {
            Self::Here(function) => function,
            Self::Shelved(_) => unreachable!("in memory since the line above"),
        }
    }
}

/// The functions by index. A shelved one is read when it is first used and
/// stays in memory from then on.
#[derive(Debug, Clone, Default)]
pub struct Functions(Vec<Slot>);

impl Functions {
    /// Functions whose bodies are on `shelf`, each with how many values it
    /// returns.
    #[must_use]
    pub fn shelved(functions: Vec<(Signature, usize)>, shelf: &Arc<dyn Shelf>) -> Self {
        let slot = |(code, (signature, returns))| {
            Slot::Shelved(Box::new(Shelved {
                signature,
                returns,
                read: OnceLock::new(),
                shelf: Arc::clone(shelf),
                code,
            }))
        };
        Self(functions.into_iter().enumerate().map(slot).collect())
    }

    #[must_use]
    pub const fn len(&self) -> usize {
        self.0.len()
    }

    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    #[must_use]
    pub fn get(&self, code: usize) -> Option<&CompiledFunction> {
        (code < self.len()).then(|| &self[code])
    }

    /// The registers that the arguments of function `code` go to, without
    /// reading its code.
    #[must_use]
    pub fn params(&self, code: usize) -> Option<&[usize]> {
        self.0.get(code).map(|slot| match slot {
            Slot::Here(function) => function.params.as_slice(),
            Slot::Shelved(it) => &it.signature.params,
        })
    }

    /// How many values function `code` returns, without reading its code.
    ///
    /// # Panics
    /// When there is no such function.
    #[must_use]
    pub fn returns(&self, code: usize) -> usize {
        match &self.0[code] {
            Slot::Here(function) => function_return_arity(function),
            Slot::Shelved(it) => it.returns,
        }
    }

    /// Why a function could not be read, once a use of it has failed.
    #[must_use]
    pub fn lost(&self) -> Option<&'static str> {
        self.0.iter().find_map(|slot| match slot {
            Slot::Shelved(it) => it.shelf.lost(),
            Slot::Here(_) => None,
        })
    }

    /// All functions in order, `None` for one that no run has used yet.
    pub fn in_memory(&self) -> impl Iterator<Item = Option<&CompiledFunction>> {
        self.0.iter().map(|slot| match slot {
            Slot::Here(function) => Some(function),
            Slot::Shelved(it) => it.read.get(),
        })
    }

    pub fn push(&mut self, function: CompiledFunction) {
        self.0.push(Slot::Here(function));
    }

    #[must_use]
    pub fn iter(&self) -> Iter<'_> {
        Iter(self.0.iter())
    }

    pub fn iter_mut(&mut self) -> IterMut<'_> {
        IterMut(self.0.iter_mut())
    }

    /// Function `code` for one look, after which a shelved one is not in memory.
    #[must_use]
    pub fn look(&self, code: usize) -> Cow<'_, CompiledFunction> {
        match &self.0[code] {
            Slot::Shelved(it) if it.read.get().is_none() => Cow::Owned(it.read()),
            _ => Cow::Borrowed(&self[code]),
        }
    }

    /// All functions in order, each for one look.
    pub fn looks(&self) -> impl Iterator<Item = Cow<'_, CompiledFunction>> {
        (0..self.len()).map(|code| self.look(code))
    }
}

impl Index<usize> for Functions {
    type Output = CompiledFunction;

    #[inline]
    fn index(&self, code: usize) -> &CompiledFunction {
        self.0[code].get()
    }
}

impl IndexMut<usize> for Functions {
    fn index_mut(&mut self, code: usize) -> &mut CompiledFunction {
        self.0[code].get_mut()
    }
}

/// All functions in order. Each one stays in memory.
#[derive(Debug, Clone)]
pub struct Iter<'a>(slice::Iter<'a, Slot>);

impl<'a> Iterator for Iter<'a> {
    type Item = &'a CompiledFunction;

    fn next(&mut self) -> Option<Self::Item> {
        self.0.next().map(Slot::get)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }
}

impl ExactSizeIterator for Iter<'_> {}

/// All functions in order, to change them.
#[derive(Debug)]
pub struct IterMut<'a>(slice::IterMut<'a, Slot>);

impl<'a> Iterator for IterMut<'a> {
    type Item = &'a mut CompiledFunction;

    fn next(&mut self) -> Option<Self::Item> {
        self.0.next().map(Slot::get_mut)
    }
}

impl<'a> IntoIterator for &'a Functions {
    type Item = &'a CompiledFunction;
    type IntoIter = Iter<'a>;

    fn into_iter(self) -> Iter<'a> {
        self.iter()
    }
}

impl<'a> IntoIterator for &'a mut Functions {
    type Item = &'a mut CompiledFunction;
    type IntoIter = IterMut<'a>;

    fn into_iter(self) -> IterMut<'a> {
        self.iter_mut()
    }
}

impl Extend<CompiledFunction> for Functions {
    fn extend<I: IntoIterator<Item = CompiledFunction>>(&mut self, functions: I) {
        self.0.extend(functions.into_iter().map(Slot::Here));
    }
}

impl FromIterator<CompiledFunction> for Functions {
    fn from_iter<I: IntoIterator<Item = CompiledFunction>>(functions: I) -> Self {
        Self(functions.into_iter().map(Slot::Here).collect())
    }
}

impl From<Vec<CompiledFunction>> for Functions {
    fn from(functions: Vec<CompiledFunction>) -> Self {
        functions.into_iter().collect()
    }
}

impl Serialize for Functions {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_seq(self.iter())
    }
}

impl<'de> Deserialize<'de> for Functions {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        Vec::deserialize(deserializer).map(Self::from)
    }
}
