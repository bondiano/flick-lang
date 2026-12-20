import Formal.MemoryMachine

/-!
# Tier 1 register bytecode: instruction set and prepared image

The Lean model of `flick-vm`'s tier 1 bytecode (`vm/flick-vm/src/engine/opcode.rs`)
at the abstraction of `Flick.MemoryMachine`: values, the heap, handlers and
intrinsics are the memory machine's, so strings, tags, labels, patterns,
binary operators and loop or effect names are numbered identities, and an
intrinsic is its `IntrinsicKind`.

Operands are dense slot numbers `0 … slots-1` of the running function, with the
parameters in `0 … params-1`; branch targets and function entries are program
counters. Code identities are the memory IR `CodeId`s of the functions: the
Rust image numbers its functions densely and maps them back through
`Prepared::ir_codes`, which the correspondence check uses.

Each constructor below mirrors one `tier1::Instr` variant, except that every
Rust instruction which runs an intrinsic into a destination slot (`Primitive`,
`StringPredicate`, `HostIntrinsic`, `HostService`, `Cli`, `AsyncOp`, `LayerOp`, `LocalArray`
and the dedicated scope, arena, cell, lazy, layer and sequence instructions)
is one `intrinsic` instruction carrying its kind and argument slots in
operand order. `construct` and `reuse` carry dictionaries like Rust's, so they
also stand for `ConstructWithDicts` and `ReuseWithDicts`.

The last eleven constructors are the fused instructions of
`vm/flick-vm/src/engine/prepare_fuse.rs`. The base translation never emits them;
their semantics are the compositions they replace.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

/-- Operand of a fused instruction: a slot, the frame variable whose `Var`
token a slot holds, or an immediate literal. -/
inductive Source where
  | slot (s : Nat)
  | cell (var : Nat)
  | imm (v : LitVal)
  deriving DecidableEq, Repr, BEq, Inhabited

/-- One tier 1 bytecode instruction. -/
inductive BInstr where
  | literal (dst : Nat) (v : LitVal)
  | label (dst name : Nat)
  | serviceTag (dst key : Nat)
  | readOwnerEvidence (dst : Nat)
  | dup (src dst : Nat)
  | drop (src : Nat)
  | binary (dst op left right : Nat)
  | not_ (dst src : Nat)
  | neg (dst num src : Nat)
  | intrinsic (dst : Nat) (kind : IntrinsicKind) (args : List Nat)
  | raise (src : Nat)
  | die (src : Nat)
  | failureRethrow (src : Nat)
  | matchFail
  | construct (dst tag : Nat) (fields dicts : List Nat) (rep : ValueRep)
      (layout : Option CellLayout)
  | dropReuse (dst obj : Nat)
  | reuse (dst obj tag : Nat) (fields dicts : List Nat) (layout : Option CellLayout)
  | reuseRecord (dst obj : Nat) (fields : List (Nat × Nat))
  | boxAggregate (dst val : Nat) (layout : Option CellLayout)
  | unboxBorrow (dst obj : Nat)
  | unboxConsume (dst obj : Nat)
  | project (dst obj field : Nat)
  | record (dst : Nat) (fields : List (Nat × Nat)) (rep : ValueRep)
  | field (site dst obj label : Nat)
  | fieldSlot (dst obj label slot : Nat)
  | update (dst obj : Nat) (fields : List (Nat × Nat))
  | match_ (dst obj pat : Nat)
  | closure (dst code : Nat) (captures : List Nat)
  | apply (dst fn arg : Nat)
  | call (dst code : Nat) (args : List Nat)
  | global (dst name : Nat)
  | dictionary (dst : Nat) (entries : List (Nat × Nat × Bool))
  | method (dst dict label : Nat)
  | structure_ (dst obj expected : Nat)
  | varMake (dst src : Nat)
  | varGet (dst var : Nat)
  | varSet (dst var val : Nat)
  | loop_ (dst id code : Nat) (args : List Nat)
  | loopExit (id : Nat) (val : Option Nat)
  | functionBoundary (dst code : Nat) (args : List Nat)
  | unwrapOption (dst opt : Nat)
  | handle (dst body : Nat) (ops : List HandlerOp) (ret errors : Option Nat)
  | perform (dst effect op : Nat) (dicts args : List Nat)
  | task (dst code : Nat) (captures : List Nat)
  | await_ (dst task : Nat)
  | within (dst owner code : Nat) (args : List Nat)
  | withOwnerEvidence (dst owner code : Nat) (args : List Nat)
  | generateStrict (dst code : Nat) (args : List Nat)
  | generateLazy (dst code : Nat) (captures : List Nat) (limit : Option Nat)
  | yield_ (dst val : Nat)
  | seqOpen (dst src : Nat)
  | seqNext (dst iter : Nat)
  | recovery (dst : Nat) (selected : Option Nat)
  | ret (value : Nat)
  | branch (cond thenPc elsePc : Nat)
  -- Fused instructions.
  | compute (dst op : Nat) (left right : Source)
  | compareBranch (op : Nat) (left right : Source) (thenPc elsePc : Nat)
  | readCell (dst var : Nat)
  | writeCell (var val : Nat)
  | updateCell (var op : Nat) (right : Source)
  | projectOwned (dst obj field : Nat)
  | matchFlag (dst obj pat : Nat)
  | matchBranch (obj pat thenPc elsePc : Nat)
  | retUnit
  | tailCall (dst code : Nat) (args : List Nat)
  | tailApply (dst fn arg : Nat)
  -- Preparation optimization instructions (#981).
  | loadPool (dst poolId hitPc : Nat)
  | closureSpec (dst baseCode specCode : Nat) (captures : List Nat)
      (guardGlobals : List (Nat × Nat)) (keptCaptures : List Nat)
      (hoisted : List (Nat × Nat)) (hitPc : Nat)
  | move (dst src : Nat)
  | jump (target : Nat)
  | guardInlined (callee : Option (Nat × Nat)) (missPc : Nat)
  | unpackOwned (object : Nat) (reuseDst : Option Nat) (dsts : List (Nat × Nat)) (hitPc : Nat)
  | performScalar (dst effect op arg : Nat)
  | tryCall (dst bodyCode calleeCode : Nat) (prependSelf : Bool)
      (guardGlobals : List (Nat × Nat)) (args : List Nat)
      (selCode : Nat) (selCaptures : List Nat) (hitPc : Nat)
  | performUnitMemo (dst effect op unit : Nat)
  -- Direct-call & scalarized calling-convention instructions (#1819).
  | callDirect (dsts : List Nat) (code : Nat) (args : List Nat)
      (guardGlobals : List (Nat × Nat)) (hitPc : Nat)
  | tailCallDirect (dsts : List Nat) (code : Nat) (args : List Nat)
      (guardGlobals : List (Nat × Nat)) (hitPc : Nat)
  | returnMulti (values : List Nat)
  -- Fused `List.get` + `Option` match instruction (#1858).
  | listGetBranch (dst : Option Nat) (index list somePc nonePc : Nat)
  -- Fused `String.char_code_at` + `Option` match instruction (#2111).
  | stringCharCodeAtBranch (dst : Option Nat) (index string somePc nonePc : Nat)
  -- Fused 3-way `PrimitiveCompare` + `Ordering` match instruction (#1849).
  | compareOrdBranch (left right ltPc eqPc gtPc : Nat)
  -- Fused list-iterator advancement and pattern-binding branch (#2112).
  | seqNextBranch (dst : Option Nat) (iter somePc nonePc fallbackPc : Nat)
  -- Fused canonical primitive-key `HashMap.get` + `Option` consumer branch (#2116).
  | hamtGetBranch (dst : Option Nat) (key map somePc nonePc fallbackPc : Nat)
  | switchTag (obj : Nat) (arms : List (Nat × Nat × Nat × Nat)) (defaultPc : Nat)
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Closed compile-time value operand in `BProgram.dictPool`. -/
inductive BPoolVal where
  | imm (v : LitVal)
  | staticClosure (code : CodeId)
  | node (idx : Nat)
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Closed heap-allocated object template in `BProgram.dictPool`. -/
inductive BPoolKind where
  | closure (code : CodeId) (captures : List BPoolVal)
  | dictionary (entries : List (Nat × Bool × BPoolVal))
  | tagged (tag : Nat) (fields dicts : List BPoolVal) (rep : ValueRep) (layout : Option CellLayout)
  | record (fields : List (Nat × BPoolVal))
  deriving DecidableEq, Repr, BEq, Inhabited

/-- One entry of the prepared closed-dictionary pool, guarded by global initializers. -/
structure BPoolEntry where
  kind : BPoolKind
  guardGlobals : List (Nat × CodeId)
  deriving DecidableEq, Repr, BEq, Inhabited

/-- A prepared function: its parameter count, slot count and code. -/
structure BFunction where
  params : Nat
  slots : Nat
  code : List BInstr
  deriving DecidableEq, Repr, BEq, Inhabited

/-- A prepared image: its functions by memory IR code identity, and the
initializer of each global. -/
structure BProgram where
  functions : List (CodeId × BFunction)
  globals : List (Nat × CodeId)
  dictPool : List BPoolEntry := []
  directFunctions : List (CodeId × BFunction) := []
  deriving DecidableEq, Repr, BEq, Inhabited

def BProgram.getFunction (bp : BProgram) (code : CodeId) : Option BFunction :=
  (bp.functions.find? fun p => p.1 == code).map Prod.snd

/-- Looks up a preparation-synthesized direct/scalarized entry point (`#1819`). -/
def BProgram.getDirectFunction (bp : BProgram) (code : CodeId) : Option BFunction :=
  (bp.directFunctions.find? fun p => p.1 == code).map Prod.snd

/-- The instruction at program counter `pc` of function `code`. -/
def BProgram.instrAt (bp : BProgram) (code : CodeId) (pc : Nat) : Option BInstr :=
  (bp.getFunction code).bind fun f => f.code[pc]?

/-- The instruction at program counter `pc` of a synthesized direct function `code`. -/
def BProgram.directInstrAt (bp : BProgram) (code : CodeId) (pc : Nat) : Option BInstr :=
  (bp.getDirectFunction code).bind fun f => f.code[pc]?

@[simp]
theorem BProgram.directInstrAt_nil {bp : BProgram} (h : bp.directFunctions = []) (c pc : Nat) :
    bp.directInstrAt c pc = none := by
  simp [BProgram.directInstrAt, BProgram.getDirectFunction, h]

/-- The image in the program form the shared machine steps use: each function
keeps only its parameter slots, and call frames start at program counter `0`. -/
def BProgram.shell (bp : BProgram) : Program :=
  { functions := bp.functions.map fun (c, f) => (c, { params := List.range f.params, body := default })
    globals := bp.globals
    bytecode := true }

end Flick.Bytecode
