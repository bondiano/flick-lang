//! The functions of a prepared program. Code that comes from a file can stay
//! there until a run first calls it.

use std::borrow::Cow;
use std::fmt;
use std::ops::{Index, IndexMut, Range};
use std::panic::{RefUnwindSafe, UnwindSafe};
use std::slice::IterMut;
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

/// The functions by index. A shelved one is read when it is first used and
/// stays in memory from then on.
#[derive(Debug, Clone)]
pub struct Functions(Home);

#[derive(Debug, Clone)]
enum Home {
    Memory(Vec<CompiledFunction>),
    Shelf(Shelved),
}

#[derive(Debug, Clone)]
struct Shelved {
    functions: Vec<ShelvedFunction>,
    shelf: Arc<dyn Shelf>,
}

#[derive(Debug, Clone)]
struct ShelvedFunction {
    signature: Signature,
    /// How many values it returns.
    returns: usize,
    read: OnceLock<Box<CompiledFunction>>,
}

impl Shelved {
    fn read(&self, code: usize) -> CompiledFunction {
        let signature = self.functions[code].signature.clone();
        CompiledFunction::new(signature, self.shelf.read(code))
    }

    #[cold]
    fn get(&self, code: usize) -> &CompiledFunction {
        self.functions[code]
            .read
            .get_or_init(|| Box::new(self.read(code)))
    }

    fn look(&self, code: usize) -> Cow<'_, CompiledFunction> {
        match self.functions[code].read.get() {
            Some(function) => Cow::Borrowed(function),
            None => Cow::Owned(self.read(code)),
        }
    }
}

impl Default for Functions {
    fn default() -> Self {
        Self(Home::Memory(Vec::new()))
    }
}

impl Functions {
    /// Functions whose bodies are on `shelf`, each with how many values it
    /// returns.
    #[must_use]
    pub fn shelved(
        functions: impl IntoIterator<Item = (Signature, usize)>,
        shelf: Arc<dyn Shelf>,
    ) -> Self {
        let function = |(signature, returns)| ShelvedFunction {
            signature,
            returns,
            read: OnceLock::new(),
        };
        let functions = functions.into_iter().map(function).collect();
        Self(Home::Shelf(Shelved { functions, shelf }))
    }

    #[must_use]
    pub const fn len(&self) -> usize {
        match &self.0 {
            Home::Memory(functions) => functions.len(),
            Home::Shelf(it) => it.functions.len(),
        }
    }

    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[must_use]
    pub fn get(&self, code: usize) -> Option<&CompiledFunction> {
        (code < self.len()).then(|| &self[code])
    }

    /// The registers that the arguments of function `code` go to, without
    /// reading its code.
    #[must_use]
    pub fn params(&self, code: usize) -> Option<&[usize]> {
        match &self.0 {
            Home::Memory(functions) => functions.get(code).map(|it| &*it.params),
            Home::Shelf(it) => it.functions.get(code).map(|it| &*it.signature.params),
        }
    }

    /// How many values function `code` returns, without reading its code.
    ///
    /// # Panics
    /// When there is no such function.
    #[must_use]
    pub fn returns(&self, code: usize) -> usize {
        match &self.0 {
            Home::Memory(functions) => function_return_arity(&functions[code]),
            Home::Shelf(it) => it.functions[code].returns,
        }
    }

    /// Why a function could not be read, once a use of it has failed.
    #[must_use]
    pub fn lost(&self) -> Option<&'static str> {
        match &self.0 {
            Home::Memory(_) => None,
            Home::Shelf(it) => it.shelf.lost(),
        }
    }

    /// All functions in order, `None` for one that no run has used yet.
    pub fn in_memory(&self) -> impl Iterator<Item = Option<&CompiledFunction>> {
        (0..self.len()).map(|code| match &self.0 {
            Home::Memory(functions) => Some(&functions[code]),
            Home::Shelf(it) => it.functions[code].read.get().map(|it| &**it),
        })
    }

    /// Function `code` for one look, after which a shelved one is not in memory.
    #[must_use]
    pub fn look(&self, code: usize) -> Cow<'_, CompiledFunction> {
        match &self.0 {
            Home::Memory(functions) => Cow::Borrowed(&functions[code]),
            Home::Shelf(it) => it.look(code),
        }
    }

    /// All functions in order, each for one look.
    pub fn looks(&self) -> impl Iterator<Item = Cow<'_, CompiledFunction>> {
        (0..self.len()).map(|code| self.look(code))
    }

    #[must_use]
    pub fn iter(&self) -> Iter<'_> {
        let left = 0..self.len();
        Iter {
            functions: self,
            left,
        }
    }

    pub fn iter_mut(&mut self) -> IterMut<'_, CompiledFunction> {
        self.all().iter_mut()
    }

    pub fn push(&mut self, function: CompiledFunction) {
        self.all().push(function);
    }

    /// The functions with none on a shelf any more.
    fn all(&mut self) -> &mut Vec<CompiledFunction> {
        if let Home::Shelf(it) = &self.0 {
            let functions = (0..it.functions.len()).map(|code| it.look(code).into_owned());
            self.0 = Home::Memory(functions.collect());
        }
        match &mut self.0 {
            Home::Memory(functions) => functions,
            Home::Shelf(_) => unreachable!("in memory since the lines above"),
        }
    }
}

impl Index<usize> for Functions {
    type Output = CompiledFunction;

    #[inline]
    fn index(&self, code: usize) -> &CompiledFunction {
        match &self.0 {
            Home::Memory(functions) => &functions[code],
            Home::Shelf(it) => it.get(code),
        }
    }
}

impl IndexMut<usize> for Functions {
    fn index_mut(&mut self, code: usize) -> &mut CompiledFunction {
        if let Home::Shelf(it) = &self.0 {
            it.get(code);
        }
        match &mut self.0 {
            Home::Memory(functions) => &mut functions[code],
            Home::Shelf(it) => {
                let read = it.functions[code].read.get_mut();
                read.expect("in memory since the lines above")
            }
        }
    }
}

/// All functions in order. Each one stays in memory.
#[derive(Debug, Clone)]
pub struct Iter<'a> {
    functions: &'a Functions,
    left: Range<usize>,
}

impl<'a> Iterator for Iter<'a> {
    type Item = &'a CompiledFunction;

    fn next(&mut self) -> Option<Self::Item> {
        self.left.next().map(|code| &self.functions[code])
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.left.size_hint()
    }
}

impl ExactSizeIterator for Iter<'_> {}

impl<'a> IntoIterator for &'a Functions {
    type Item = &'a CompiledFunction;
    type IntoIter = Iter<'a>;

    fn into_iter(self) -> Iter<'a> {
        self.iter()
    }
}

impl<'a> IntoIterator for &'a mut Functions {
    type Item = &'a mut CompiledFunction;
    type IntoIter = IterMut<'a, CompiledFunction>;

    fn into_iter(self) -> IterMut<'a, CompiledFunction> {
        self.iter_mut()
    }
}

impl Extend<CompiledFunction> for Functions {
    fn extend<I: IntoIterator<Item = CompiledFunction>>(&mut self, functions: I) {
        self.all().extend(functions);
    }
}

impl FromIterator<CompiledFunction> for Functions {
    fn from_iter<I: IntoIterator<Item = CompiledFunction>>(functions: I) -> Self {
        Self::from(Vec::from_iter(functions))
    }
}

impl From<Vec<CompiledFunction>> for Functions {
    fn from(functions: Vec<CompiledFunction>) -> Self {
        Self(Home::Memory(functions))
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
