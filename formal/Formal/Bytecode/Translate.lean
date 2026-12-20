import Formal.Bytecode.Step

/-!
# The base translation from memory IR to tier 1 bytecode

`translate` mirrors `vm/flick-vm/src/engine/prepare.rs` before fusion: one
instruction per memory IR instruction and exit, laid out in preorder with a
branch followed by its then block and then its else block. Each `Let` and each
`Dup` gets a fresh slot after the parameter slots, and slots are never reused.

`Tokens` follows Rust's `Tokens`: the slots that hold each local's owned
tokens, newest first. Consuming a local takes its newest token, borrowing it
reads that token, and binding pushes a new one. The list is kept in the order
the memory machine keeps a frame's locals, newest binding first and the
parameters last in order, so it lines up with the frame entry for entry.

`translate` succeeds on every program `prepare` accepts and fails where
`prepare` reports an unsupported operation, except that it does not repeat the
arity checks Rust makes for the intrinsics the model groups into one kind.
`Error.invalid` stands for what `memory::validate_program` rejects first:
consuming a dead local, duplicate parameters, or a call to a missing function.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

inductive Error where
  | invalid
  | unsupported
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Lets a certificate decide `translate p = .ok b`. -/
instance : DecidableEq (Except Error BProgram) := fun
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => h (by cases e; rfl))
  | .error a, .error b =>
      if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => h (by cases e; rfl))
  | .ok _, .error _ => isFalse (fun e => by cases e)
  | .error _, .ok _ => isFalse (fun e => by cases e)

/-- Each local's owned tokens: `(local, slot)`, newest first. -/
abbrev Tokens := List (Local × Nat)

/-- Consume the newest token of `l`. -/
def takeTok (T : Tokens) (l : Local) : Except Error (Nat × Tokens) :=
  match T with
  | [] => .error .invalid
  | (k, s) :: rest =>
      if k == l then .ok (s, rest)
      else match takeTok rest l with
        | .ok (s', rest') => .ok (s', (k, s) :: rest')
        | .error e => .error e

/-- Borrow the newest token of `l`. -/
def peekTok (T : Tokens) (l : Local) : Except Error Nat :=
  match T.find? (fun p => p.1 == l) with
  | some (_, s) => .ok s
  | none => .error .invalid

/-- Consume one token for each of `ls`, in order. -/
def takeToks (T : Tokens) : List Local → Except Error (List Nat × Tokens)
  | [] => .ok ([], T)
  | l :: ls => do
      let (s, T) ← takeTok T l
      let (ss, T) ← takeToks T ls
      pure (s :: ss, T)

/-- Consume the token of an optional local. -/
def takeOpt (T : Tokens) : Option Local → Except Error (Option Nat × Tokens)
  | none => .ok (none, T)
  | some l => do
      let (s, T) ← takeTok T l
      pure (some s, T)

/-- Consume the field locals of a labelled list, keeping the labels. -/
def takeFields (T : Tokens) (fields : List (Nat × Local)) :
    Except Error (List (Nat × Nat) × Tokens) := do
  let (ss, T) ← takeToks T (fields.map Prod.snd)
  pure ((fields.map Prod.fst).zip ss, T)

/-- The handler operation `o` with its function in slot `s`. -/
def _root_.Flick.MemoryMachine.HandlerOp.withFn (o : HandlerOp) (s : Nat) : HandlerOp :=
  { o with fnLocal := s }

/-- `.ok` when the program has function `code`, as validation requires. -/
def needCode (p : Program) (code : CodeId) : Except Error Unit :=
  if (p.getFunction code).isSome then .ok () else .error .invalid

/-- The instruction for an intrinsic. Rust gives `Raise`, `EffectDie`,
`FailureRethrow` and `MatchFail` destination-free instructions and only at
these arities; every other intrinsic writes `dst`. -/
def transIntrinsic (kind : IntrinsicKind) (args : List Local) (dst : Nat) (T : Tokens) :
    Except Error (BInstr × Tokens) :=
  match kind, args with
  | .raise, [a] => do let (s, T) ← takeTok T a; pure (.raise s, T)
  | .raise, _ => .error .unsupported
  | .effectDie, [a] => do let (s, T) ← takeTok T a; pure (.die s, T)
  | .effectDie, _ => .error .unsupported
  | .failureRethrow, [a] => do let (s, T) ← takeTok T a; pure (.failureRethrow s, T)
  | .failureRethrow, _ => .error .unsupported
  | .matchFail, [] => .ok (.matchFail, T)
  | .matchFail, _ => .error .unsupported
  | kind, args => do let (ss, T) ← takeToks T args; pure (.intrinsic dst kind ss, T)

/-- The instruction for `let binding = op` with destination slot `dst`, the
tokens after its operands, and the next record-read site. Field reads number
their sites across the whole image, as Rust's `record_read_sites` does. -/
def transOp (p : Program) (op : MemOp) (dst : Nat) (T : Tokens) (site : Nat) :
    Except Error (BInstr × Tokens × Nat) :=
  match op with
  | .literal v => .ok (.literal dst v, T, site)
  | .construct tag fields rep layout => do
      let (fs, T) ← takeToks T fields
      pure (.construct dst tag fs [] rep layout, T, site)
  | .constructWithDicts tag fields dicts rep layout => do
      let (fs, T) ← takeToks T fields
      let (ds, T) ← takeToks T dicts
      pure (.construct dst tag fs ds rep layout, T, site)
  | .project obj field _ => do
      let s ← peekTok T obj
      pure (.project dst s field, T, site)
  | .record fields rep => do
      let (fs, T) ← takeFields T fields
      pure (.record dst fs rep, T, site)
  | .field obj label => do
      let s ← peekTok T obj
      pure (.field site dst s label, T, site + 1)
  | .fieldSlot obj label slot => do
      let s ← peekTok T obj
      pure (.fieldSlot dst s label slot, T, site)
  | .match_ obj pat _ => do
      let s ← peekTok T obj
      pure (.match_ dst s pat, T, site)
  | .update obj fields => do
      let (s, T) ← takeTok T obj
      let (fs, T) ← takeFields T fields
      pure (.update dst s fs, T, site)
  | .closure code captures => do
      needCode p code
      let (cs, T) ← takeToks T captures
      pure (.closure dst code cs, T, site)
  | .task code captures => do
      needCode p code
      let (cs, T) ← takeToks T captures
      pure (.task dst code cs, T, site)
  | .await_ task => do
      let (s, T) ← takeTok T task
      pure (.await_ dst s, T, site)
  | .apply fn arg => do
      let (f, T) ← takeTok T fn
      let (a, T) ← takeTok T arg
      pure (.apply dst f a, T, site)
  | .call code args => do
      needCode p code
      let (as, T) ← takeToks T args
      pure (.call dst code as, T, site)
  | .within owner code args => do
      needCode p code
      let (o, T) ← takeTok T owner
      let (as, T) ← takeToks T args
      pure (.within dst o code as, T, site)
  | .readOwnerEvidence => .ok (.readOwnerEvidence dst, T, site)
  | .withOwnerEvidence owner code args => do
      needCode p code
      let (o, T) ← takeTok T owner
      let (as, T) ← takeToks T args
      pure (.withOwnerEvidence dst o code as, T, site)
  | .global name =>
      if (p.getGlobal name).isSome then .ok (.global dst name, T, site) else .error .invalid
  | .binary op l r => do
      let (a, T) ← takeTok T l
      let (b, T) ← takeTok T r
      pure (.binary dst op a b, T, site)
  | .not_ a => do
      let (s, T) ← takeTok T a
      pure (.not_ dst s, T, site)
  | .neg num a => do
      let (s, T) ← takeTok T a
      pure (.neg dst num s, T, site)
  | .intrinsic kind args => do
      let (i, T) ← transIntrinsic kind args dst T
      pure (i, T, site)
  | .dropReuse obj => do
      let (s, T) ← takeTok T obj
      pure (.dropReuse dst s, T, site)
  | .reuse obj tag fields rep layout =>
      match rep with
      | .aggregate | .cStruct _ => .error .unsupported
      | .cell => do
          let (o, T) ← takeTok T obj
          let (fs, T) ← takeToks T fields
          pure (.reuse dst o tag fs [] layout, T, site)
  | .reuseWithDicts obj tag fields dicts rep layout =>
      match rep with
      | .aggregate | .cStruct _ => .error .unsupported
      | .cell => do
          let (o, T) ← takeTok T obj
          let (fs, T) ← takeToks T fields
          let (ds, T) ← takeToks T dicts
          pure (.reuse dst o tag fs ds layout, T, site)
  | .reuseRecord obj fields => do
      let (o, T) ← takeTok T obj
      let (fs, T) ← takeFields T fields
      pure (.reuseRecord dst o fs, T, site)
  | .boxAggregate val layout => do
      let (s, T) ← takeTok T val
      pure (.boxAggregate dst s layout, T, site)
  | .unboxBorrow obj => do
      let s ← peekTok T obj
      pure (.unboxBorrow dst s, T, site)
  | .unboxConsume obj => do
      let (s, T) ← takeTok T obj
      pure (.unboxConsume dst s, T, site)
  | .handle body effects ret errors => do
      let (b, T) ← takeTok T body
      let ops := effects.flatMap HandlerEffect.ops
      let (fs, T) ← takeToks T (ops.map HandlerOp.fnLocal)
      let (r, T) ← takeOpt T ret
      let (e, T) ← takeOpt T errors
      pure (.handle dst b (ops.zipWith HandlerOp.withFn fs) r e, T, site)
  | .perform effect name dicts args => do
      let (ds, T) ← takeToks T dicts
      let (as, T) ← takeToks T args
      pure (.perform dst effect name ds as, T, site)
  | .serviceTag key => .ok (.serviceTag dst key, T, site)
  | .dictionary entries => do
      let (ss, T) ← takeToks T (entries.map fun e => e.2.local)
      pure (.dictionary dst ((entries.zip ss).map fun es => (es.1.1, es.2, es.1.2.isGetter)), T, site)
  | .method dict label => do
      let s ← peekTok T dict
      pure (.method dst s label, T, site)
  | .structure_ obj expected => do
      let s ← peekTok T obj
      pure (.structure_ dst s expected, T, site)
  | .recoveryResult selected => do
      let (s, T) ← takeOpt T selected
      pure (.recovery dst s, T, site)
  | .varMake init => do
      let (s, T) ← takeTok T init
      pure (.varMake dst s, T, site)
  | .varGet var => do
      let (s, T) ← takeTok T var
      pure (.varGet dst s, T, site)
  | .varSet var val => do
      let (v, T) ← takeTok T var
      let (x, T) ← takeTok T val
      pure (.varSet dst v x, T, site)
  | .loop_ id code args => do
      needCode p code
      let (as, T) ← takeToks T args
      pure (.loop_ dst id code as, T, site)
  | .loopExit id val => do
      let (v, T) ← takeOpt T val
      pure (.loopExit id v, T, site)
  | .functionBoundary code args => do
      needCode p code
      let (as, T) ← takeToks T args
      pure (.functionBoundary dst code as, T, site)
  | .unwrapOption opt => do
      let (s, T) ← takeTok T opt
      pure (.unwrapOption dst s, T, site)
  | .generateStrict code args => do
      needCode p code
      let (as, T) ← takeToks T args
      pure (.generateStrict dst code as, T, site)
  | .generateLazy code captures limit _ => do
      needCode p code
      let (cs, T) ← takeToks T captures
      let (l, T) ← takeOpt T limit
      pure (.generateLazy dst code cs l, T, site)
  | .yield_ val => do
      let (s, T) ← takeTok T val
      pure (.yield_ dst s, T, site)
  | .seqOpen src => do
      let (s, T) ← takeTok T src
      pure (.seqOpen dst s, T, site)
  | .seqNext iter => do
      let (s, T) ← takeTok T iter
      pure (.seqNext dst s, T, site)
  | .label name => .ok (.label dst name, T, site)
  | .foreignCall _ _ => .error .unsupported

/-- The instructions of a block's straight-line part: tokens, next free slot
and next site after it. -/
def transInstrs (p : Program) : List Instr → Tokens → Nat → Nat →
    Except Error (List BInstr × Tokens × Nat × Nat)
  | [], T, next, site => .ok ([], T, next, site)
  | .let_ binding op :: rest, T, next, site => do
      let (i, T, site) ← transOp p op next T site
      let (is, T, next, site) ← transInstrs p rest ((binding, next) :: T) (next + 1) site
      pure (i :: is, T, next, site)
  | .dup l :: rest, T, next, site => do
      let s ← peekTok T l
      let i := BInstr.dup s next
      let (is, T, next, site) ← transInstrs p rest ((l, next) :: T) (next + 1) site
      pure (i :: is, T, next, site)
  | .drop l :: rest, T, next, site => do
      let (s, T) ← takeTok T l
      let (is, T, next, site) ← transInstrs p rest T next site
      pure (.drop s :: is, T, next, site)

mutual
  /-- The code of `blk` placed at program counter `base`, with the next free
  slot and site after it. -/
  def transBlock (p : Program) : Block → Tokens → Nat → Nat → Nat →
      Except Error (List BInstr × Nat × Nat)
    | .mk instrs exit, T, next, site, base => do
        let (is, T, next, site) ← transInstrs p instrs T next site
        let (es, next, site) ← transExit p exit T next site (base + is.length)
        pure (is ++ es, next, site)

  /-- The code of a block exit placed at program counter `base`. -/
  def transExit (p : Program) : BlockExit → Tokens → Nat → Nat → Nat →
      Except Error (List BInstr × Nat × Nat)
    | .ret l, T, next, site, _ => do
        let (s, _) ← takeTok T l
        pure ([.ret s], next, site)
    | .branch c thenBlk elseBlk, T, next, site, base => do
        let (cs, T) ← takeTok T c
        let (tc, next, site) ← transBlock p thenBlk T next site (base + 1)
        let (ec, next, site) ← transBlock p elseBlk T next site (base + 1 + tc.length)
        pure (.branch cs (base + 1) (base + 1 + tc.length) :: tc ++ ec, next, site)
end

/-- `true` when `xs` has no repeated element. -/
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupB xs

/-- The prepared function: parameters in slots `0 … n-1`. -/
def transFunction (p : Program) (fn : Function) (site : Nat) : Except Error (BFunction × Nat) :=
  if nodupB fn.params then do
    let n := fn.params.length
    let (code, slots, site) ← transBlock p fn.body (fn.params.zip (List.range n)) n site 0
    pure ({ params := n, slots, code }, site)
  else .error .invalid

/-- The prepared functions, in program order, numbering record-read sites
across all of them. -/
def transFunctions (p : Program) : List (CodeId × Function) → Nat →
    Except Error (List (CodeId × BFunction))
  | [], _ => .ok []
  | (code, fn) :: rest, site => do
      let (bf, site) ← transFunction p fn site
      let bfs ← transFunctions p rest site
      pure ((code, bf) :: bfs)

/-- The base translation of a memory IR program to a bytecode image. -/
def translate (p : Program) : Except Error BProgram := do
  let functions ← transFunctions p p.functions 0
  pure { functions, globals := p.globals }

end Flick.Bytecode
