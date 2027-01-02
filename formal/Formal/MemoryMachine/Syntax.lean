import Formal.MemoryMachine.Static

/-!
# Full Memory IR Syntax and Rule Names (#979)

Defines the Lean syntax of `flick_ir::memory` covering every `Operation`
(all variants), `Instruction` (`Let`, `Dup`, `Drop`), `Exit` (`Return`,
`Branch`), and `Intrinsic` semantic class, together with the canonical
`RuleName` table shared one-to-one with `flick-vm`'s Tier 0 stepper.
-/

namespace Flick.MemoryMachine

abbrev Local := Nat
abbrev CodeId := Nat
abbrev ObjId := Nat
abbrev CellId := Nat
abbrev OwnerId := Nat
abbrev ArenaId := Nat
abbrev VarId := Nat
abbrev LazyId := Nat
abbrev IterId := Nat
abbrev ContId := Nat
abbrev ActId := Nat
abbrev FiberId := Nat

/-- Effect operation dispatch class, matching `flick_ir::OpClass`. -/
inductive OpClass where
  | tail
  | abort
  | control
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Value representation, matching `flick_ir::memory::ValueRep`. A
`cStruct` value is a plain-data `@c "struct"` whose fields a target may store
as the C bytes of layout `layout` of `Program.cStructs`. It has cell
semantics: it is the same heap object as a `cell` (the memory IR has no
by-value record, so the record forms could not be aggregates), and it is
never a reuse candidate. -/
inductive ValueRep where
  | cell
  | aggregate
  | cStruct (layout : Nat)
  deriving DecidableEq, Repr, BEq, Inhabited

/-- A plain-data C field, matching `flick_ir::memory::CField`; `struct i` is
layout `i`, stored inline. -/
inductive CField where
  | bool | int8 | int16 | int32 | int64 | uint8 | uint16 | uint32 | uint64
  | float32 | float64
  | struct (layout : Nat)
  deriving DecidableEq, Repr, BEq, Inhabited

/-- How a C struct appears as a Flick value, matching
`flick_ir::memory::CStructForm`; tags, labels and type names are ids. -/
inductive CStructForm where
  | tagged (tag : Nat)
  | taggedRecord (tag : Nat) (labels : List Nat)
  | record (name : Nat) (labels : List Nat)
  deriving DecidableEq, Repr, BEq, Inhabited

/-- The C layout of one plain-data struct, matching
`flick_ir::memory::CStructLayout`: fields in value order, each at its byte
offset. -/
structure CStructLayout where
  form : CStructForm
  size : Nat
  align : Nat
  fields : List (Nat × CField)
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Target-independent cell layout descriptor, matching `flick_ir::memory::CellLayout`. -/
structure CellLayout where
  capacity : Nat
  align : Nat
  ownership : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Literal values in `Operation::Literal`. -/
inductive LitVal where
  | unit
  | bool (b : Bool)
  | int (n : Int)
  | str (hash : Nat)
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Dictionary entry kind, matching `flick_ir::memory::DictionaryEntry`. -/
inductive DictEntry where
  | val (localId : Local)
  | getter (localId : Local)
  deriving DecidableEq, Repr, BEq, Inhabited

/-- The local a dictionary entry consumes. -/
def DictEntry.local : DictEntry → Local
  | .val l | .getter l => l

/-- Whether a dictionary entry is a getter. -/
def DictEntry.isGetter : DictEntry → Bool
  | .val _ => false
  | .getter _ => true

/-- Handler operation metadata, matching `flick_ir::memory::HandlerOperation`. -/
structure HandlerOp where
  effect : Nat
  name : Nat
  cls : OpClass
  dicts : Nat
  arity : Nat
  fnLocal : Local
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Handler effect group: `flick_ir::memory::HandlerEffect` as if `record` were
set, so a failure of each `tail` arm arrives at the call. -/
structure HandlerEffect where
  effect : Nat
  ops : List HandlerOp
  deriving DecidableEq, Repr, BEq, Inhabited

/-- The six checked local array primitives. Dynamic bounds errors are
handled in Flick before a load or store reaches this machine. -/
inductive LocalArrayOp where
  | make | fromList | length | load | store | toList
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Semantic classification of `flick_ir::memory::Intrinsic` for operational stepping. -/
inductive IntrinsicKind where
  | localArray (op : LocalArrayOp)
  | refMake
  | refGet
  | refSet
  | refModify
  | refSame
  | scopeRun
  | scopeCurrent
  | scopeAddFinalizer
  | scopeAddFinalizerExit
  | scopeAddClose
  | acquireRelease
  | bracket
  | uninterruptible
  | arenaMake
  | arenaAlloc
  | arenaGet
  | arena (op : ArenaOp)
  | raise
  | try_
  | fromResult
  | matchFail
  | effectExit
  | effectDie
  | effectCatchDefect
  | failureRethrow
  | lazyMake
  | lazyMakeLocal
  | lazyForce
  | layerSucceed
  | layerRun
  | layerMerge
  | fiberSpawn
  | fiberJoin
  | fiberYield
  | fiberInterrupt
  | asyncOther (tag : Nat)
  | hostPrint
  | hostPrimitive (tag : Nat)
  | hostService (tag : Nat)
  | cli (tag : Nat)
  | pure (tag : Nat)
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Complete operational AST for each `flick_ir::memory::Operation` variant. -/
inductive MemOp where
  | literal (val : LitVal)
  | construct (tag : Nat) (fields : List Local) (rep : ValueRep) (layout : Option CellLayout)
  | constructWithDicts (tag : Nat) (fields dicts : List Local)
      (rep : ValueRep) (layout : Option CellLayout)
  | project (obj : Local) (field : Nat) (rep : ValueRep)
  | record (fields : List (Nat × Local)) (rep : ValueRep)
  | field (obj : Local) (label : Nat)
  | match_ (obj : Local) (patId : Nat) (rep : ValueRep)
  | update (obj : Local) (fields : List (Nat × Local))
  | closure (code : CodeId) (captures : List Local)
  | task (code : CodeId) (captures : List Local)
  | await_ (taskLocal : Local)
  | apply (fn arg : Local)
  | call (code : CodeId) (args : List Local)
  | within (owner : Local) (code : CodeId) (args : List Local)
  | readOwnerEvidence
  | withOwnerEvidence (owner : Local) (code : CodeId) (args : List Local)
  | global (name : Nat)
  | binary (op : Nat) (left right : Local)
  | not_ (arg : Local)
  | neg (numKind : Nat) (arg : Local)
  | intrinsic (kind : IntrinsicKind) (args : List Local)
  | dropReuse (obj : Local)
  | reuse (obj : Local) (tag : Nat) (fields : List Local)
      (rep : ValueRep) (layout : Option CellLayout)
  | reuseWithDicts (obj : Local) (tag : Nat) (fields dicts : List Local)
      (rep : ValueRep) (layout : Option CellLayout)
  | reuseRecord (obj : Local) (fields : List (Nat × Local))
  | boxAggregate (val : Local) (layout : Option CellLayout)
  | unboxBorrow (obj : Local)
  | unboxConsume (obj : Local)
  | handle (body : Local) (effects : List HandlerEffect) (ret errors : Option Local)
  | perform (effect op : Nat) (dicts args : List Local)
  | serviceTag (key : Nat)
  | dictionary (entries : List (Nat × DictEntry))
  | method (dict : Local) (label : Nat)
  | structure_ (obj : Local) (expected : Nat)
  | recoveryResult (selected : Option Local)
  | varMake (init : Local)
  | varGet (varLocal : Local)
  | varSet (varLocal val : Local)
  | loop_ (id : Nat) (code : CodeId) (args : List Local)
  | loopExit (id : Nat) (val : Option Local)
  | functionBoundary (code : CodeId) (args : List Local)
  | unwrapOption (opt : Local)
  | generateStrict (code : CodeId) (args : List Local)
  | generateLazy (code : CodeId) (captures : List Local) (limit : Option Local) (sync : Bool)
  | yield_ (val : Local)
  | seqOpen (src : Local)
  | seqNext (iter : Local)
  | label (name : Nat)
  | foreignCall (specId : Nat) (args : List Local)
  | fieldSlot (obj : Local) (label slot : Nat)
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Memory IR instruction, matching `flick_ir::memory::Instruction`. -/
inductive Instr where
  | let_ (binding : Local) (op : MemOp)
  | dup (localId : Local)
  | drop (localId : Local)
  deriving DecidableEq, Repr, BEq, Inhabited

mutual
  /-- Memory IR block exit, matching `flick_ir::memory::Exit`. -/
  inductive BlockExit where
    | ret (localId : Local)
    | branch (cond : Local) (thenBlk elseBlk : Block)
    deriving Repr, BEq, Inhabited

  /-- Memory IR block, matching `flick_ir::memory::Block`. -/
  inductive Block where
    | mk (instrs : List Instr) (exit : BlockExit)
    deriving Repr, BEq, Inhabited
end

def Block.instrs : Block → List Instr
  | .mk ins _ => ins

def Block.exit : Block → BlockExit
  | .mk _ ex => ex

structure Function where
  params : List Local
  body : Block
  deriving Repr, BEq, Inhabited

structure Program where
  functions : List (CodeId × Function)
  globals : List (Nat × CodeId)
  /-- Set for the program form of a prepared bytecode image: its call frames
  start at program counter `0` of the called function instead of in its body
  block, and its parameter keys are the slots `0 … n-1`. -/
  bytecode : Bool := false
  /-- C layouts of the plain-data `@c "struct"` values, indexed by
  `ValueRep.cStruct`. -/
  cStructs : List CStructLayout := []
  deriving Repr, BEq, Inhabited

def Program.getFunction (prog : Program) (code : CodeId) : Option Function :=
  (prog.functions.find? fun p => p.1 == code).map Prod.snd

def Program.getGlobal (prog : Program) (name : Nat) : Option CodeId :=
  (prog.globals.find? fun p => p.1 == name).map Prod.snd

/-- Canonical Lean rule names for every memory IR instruction, operation,
exit, handler transition, unwind step, C0–C6 scope-close phase, cooperative
fiber scheduler transition, and host oracle call. -/
inductive RuleName where
  -- Core instructions & exits
  | instr_dup
  | instr_drop
  | exit_return
  | exit_branch_true
  | exit_branch_false
  -- Memory operation rules
  | op_literal
  | op_construct
  | op_construct_with_dicts
  | op_project
  | op_record
  | op_field
  | op_match
  | op_update
  | op_closure
  | op_task
  | op_await
  | op_apply
  | op_call
  | op_within
  | op_read_owner_evidence
  | op_with_owner_evidence
  | op_global
  | op_binary
  | op_not
  | op_neg
  | op_intrinsic
  | op_drop_reuse
  | op_reuse
  | op_reuse_with_dicts
  | op_reuse_record
  | op_box_aggregate
  | op_unbox_borrow
  | op_unbox_consume
  | op_handle
  | op_perform
  | op_service_tag
  | op_dictionary
  | op_method
  | op_structure
  | op_recovery_result
  | op_var_make
  | op_var_get
  | op_var_set
  | op_loop
  | op_loop_exit
  | op_function_boundary
  | op_unwrap_option
  | op_generate_strict
  | op_generate_lazy
  | op_yield
  | op_seq_open
  | op_seq_next
  | op_label
  | op_foreign_call
  -- Specialized intrinsic rules (cells, scopes, arenas, exceptions, lazy, layers, fibers, host)
  | intrinsic_ref_make
  | intrinsic_ref_get
  | intrinsic_ref_set
  | intrinsic_ref_modify
  | intrinsic_ref_same
  | intrinsic_scope_run
  | intrinsic_scope_current
  | intrinsic_scope_add_finalizer
  | intrinsic_scope_add_finalizer_exit
  | intrinsic_scope_add_close
  | intrinsic_acquire_release
  | intrinsic_bracket
  | intrinsic_uninterruptible
  | intrinsic_arena_make
  | intrinsic_arena_alloc
  | intrinsic_arena_get
  | intrinsic_raise
  | intrinsic_try
  | intrinsic_from_result
  | intrinsic_match_fail
  | intrinsic_effect_exit
  | intrinsic_effect_die
  | intrinsic_effect_catch_defect
  | intrinsic_failure_rethrow
  | intrinsic_lazy_make
  | intrinsic_lazy_force
  | intrinsic_layer_succeed
  | intrinsic_layer_run
  | intrinsic_layer_merge
  | intrinsic_pure
  -- Handler & one-shot continuation rules
  | handler_tail
  | handler_abort
  | handler_control
  | control_resume
  | control_resume_twice
  | control_discontinue
  -- Unwinding & discard rules
  | unwind_frame
  | unwind_catch
  | unwind_catch_defect
  | unwind_capture_exit
  | unwind_handler_error
  | unwind_scope
  | unwind_discontinue
  | unwind_halt
  | discard_frame
  | discard_scope
  | discard_done
  -- C0–C6 owner/scope close rules
  | scope_close_hooks
  | scope_close_children
  | scope_close_finalizer
  | scope_retire_arenas
  | scope_close_idempotent
  -- Cooperative fiber scheduler rules
  | fiber_spawn
  | fiber_join
  | fiber_yield
  | fiber_interrupt
  | fiber_switch
  | fiber_complete
  | fiber_deadlock
  -- Host oracle & terminal/fault rules
  | host_call
  | defect_raise
  | fault_out_of_fuel
  | halt_ok
  | halt_raised
  | halt_fault
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Canonical rule name for each `IntrinsicKind`. -/
def IntrinsicKind.ruleName : IntrinsicKind → RuleName
  | .refMake => .intrinsic_ref_make
  | .refGet => .intrinsic_ref_get
  | .refSet => .intrinsic_ref_set
  | .refModify => .intrinsic_ref_modify
  | .refSame => .intrinsic_ref_same
  | .scopeRun => .intrinsic_scope_run
  | .scopeCurrent => .intrinsic_scope_current
  | .scopeAddFinalizer => .intrinsic_scope_add_finalizer
  | .scopeAddFinalizerExit => .intrinsic_scope_add_finalizer_exit
  | .scopeAddClose => .intrinsic_scope_add_close
  | .acquireRelease => .intrinsic_acquire_release
  | .bracket => .intrinsic_bracket
  | .uninterruptible => .intrinsic_uninterruptible
  | .arenaMake => .intrinsic_arena_make
  | .arenaAlloc => .intrinsic_arena_alloc
  | .arenaGet => .intrinsic_arena_get
  | .raise => .intrinsic_raise
  | .try_ => .intrinsic_try
  | .fromResult => .intrinsic_from_result
  | .matchFail => .intrinsic_match_fail
  | .effectExit => .intrinsic_effect_exit
  | .effectDie => .intrinsic_effect_die
  | .effectCatchDefect => .intrinsic_effect_catch_defect
  | .failureRethrow => .intrinsic_failure_rethrow
  | .lazyMake | .lazyMakeLocal => .intrinsic_lazy_make
  | .lazyForce => .intrinsic_lazy_force
  | .layerSucceed => .intrinsic_layer_succeed
  | .layerRun => .intrinsic_layer_run
  | .layerMerge => .intrinsic_layer_merge
  | .fiberSpawn => .fiber_spawn
  | .fiberJoin => .fiber_join
  | .fiberYield => .fiber_yield
  | .fiberInterrupt => .fiber_interrupt
  | .asyncOther _ | .localArray _ | .arena _ => .op_intrinsic
  | .hostPrint | .hostPrimitive _ | .hostService _ | .cli _ => .host_call
  | .pure _ => .intrinsic_pure

/-- Canonical top-level rule name for each `MemOp` variant. -/
def MemOp.ruleName : MemOp → RuleName
  | .literal _ => .op_literal
  | .construct .. => .op_construct
  | .constructWithDicts .. => .op_construct_with_dicts
  | .project .. => .op_project
  | .record .. => .op_record
  | .field .. | .fieldSlot .. => .op_field
  | .match_ .. => .op_match
  | .update .. => .op_update
  | .closure .. => .op_closure
  | .task .. => .op_task
  | .await_ .. => .op_await
  | .apply .. => .op_apply
  | .call .. => .op_call
  | .within .. => .op_within
  | .readOwnerEvidence => .op_read_owner_evidence
  | .withOwnerEvidence .. => .op_with_owner_evidence
  | .global .. => .op_global
  | .binary .. => .op_binary
  | .not_ .. => .op_not
  | .neg .. => .op_neg
  | .intrinsic kind _ => kind.ruleName
  | .dropReuse .. => .op_drop_reuse
  | .reuse .. => .op_reuse
  | .reuseWithDicts .. => .op_reuse_with_dicts
  | .reuseRecord .. => .op_reuse_record
  | .boxAggregate .. => .op_box_aggregate
  | .unboxBorrow .. => .op_unbox_borrow
  | .unboxConsume .. => .op_unbox_consume
  | .handle .. => .op_handle
  | .perform .. => .op_perform
  | .serviceTag .. => .op_service_tag
  | .dictionary .. => .op_dictionary
  | .method .. => .op_method
  | .structure_ .. => .op_structure
  | .recoveryResult .. => .op_recovery_result
  | .varMake .. => .op_var_make
  | .varGet .. => .op_var_get
  | .varSet .. => .op_var_set
  | .loop_ .. => .op_loop
  | .loopExit .. => .op_loop_exit
  | .functionBoundary .. => .op_function_boundary
  | .unwrapOption .. => .op_unwrap_option
  | .generateStrict .. => .op_generate_strict
  | .generateLazy .. => .op_generate_lazy
  | .yield_ .. => .op_yield
  | .seqOpen .. => .op_seq_open
  | .seqNext .. => .op_seq_next
  | .label .. => .op_label
  | .foreignCall .. => .op_foreign_call

def Instr.ruleName : Instr → RuleName
  | .let_ _ op => op.ruleName
  | .dup _ => .instr_dup
  | .drop _ => .instr_drop

/-- All canonical `RuleName` values, pinned against Rust's exhaustive rule table. -/
def RuleName.all : List RuleName :=
  [ .instr_dup, .instr_drop, .exit_return, .exit_branch_true, .exit_branch_false
  , .op_literal, .op_construct, .op_construct_with_dicts, .op_project
  , .op_record, .op_field, .op_match, .op_update
  , .op_closure, .op_task, .op_await, .op_apply, .op_call
  , .op_within, .op_read_owner_evidence, .op_with_owner_evidence, .op_global
  , .op_binary, .op_not, .op_neg, .op_intrinsic
  , .op_drop_reuse, .op_reuse, .op_reuse_with_dicts, .op_reuse_record
  , .op_box_aggregate, .op_unbox_borrow, .op_unbox_consume
  , .op_handle, .op_perform, .op_service_tag
  , .op_dictionary, .op_method, .op_structure, .op_recovery_result
  , .op_var_make, .op_var_get, .op_var_set
  , .op_loop, .op_loop_exit, .op_function_boundary, .op_unwrap_option
  , .op_generate_strict, .op_generate_lazy, .op_yield, .op_seq_open, .op_seq_next
  , .op_label, .op_foreign_call
  , .intrinsic_ref_make, .intrinsic_ref_get, .intrinsic_ref_set
  , .intrinsic_ref_modify, .intrinsic_ref_same
  , .intrinsic_scope_run, .intrinsic_scope_current
  , .intrinsic_scope_add_finalizer, .intrinsic_scope_add_finalizer_exit
  , .intrinsic_scope_add_close, .intrinsic_acquire_release
  , .intrinsic_bracket, .intrinsic_uninterruptible
  , .intrinsic_arena_make, .intrinsic_arena_alloc, .intrinsic_arena_get
  , .intrinsic_raise, .intrinsic_try, .intrinsic_from_result, .intrinsic_match_fail
  , .intrinsic_effect_exit, .intrinsic_effect_die
  , .intrinsic_effect_catch_defect, .intrinsic_failure_rethrow
  , .intrinsic_lazy_make, .intrinsic_lazy_force
  , .intrinsic_layer_succeed, .intrinsic_layer_run, .intrinsic_layer_merge
  , .intrinsic_pure
  , .handler_tail, .handler_abort, .handler_control
  , .control_resume, .control_resume_twice, .control_discontinue
  , .unwind_frame, .unwind_catch, .unwind_catch_defect, .unwind_capture_exit
  , .unwind_handler_error, .unwind_scope, .unwind_discontinue, .unwind_halt
  , .discard_frame, .discard_scope, .discard_done
  , .scope_close_hooks, .scope_close_children, .scope_close_finalizer
  , .scope_retire_arenas, .scope_close_idempotent
  , .fiber_spawn, .fiber_join, .fiber_yield, .fiber_interrupt
  , .fiber_switch, .fiber_complete, .fiber_deadlock
  , .host_call, .defect_raise, .fault_out_of_fuel
  , .halt_ok, .halt_raised, .halt_fault ]

theorem RuleName.mem_all (r : RuleName) : r ∈ RuleName.all := by
  cases r <;> simp [RuleName.all]

/-- Structural validation of a single `MemOp` against `prog`. -/
def ValidOp (prog : Program) : MemOp → Prop
  | .call code args => ∃ f, prog.getFunction code = some f ∧ f.params.length = args.length
  | .within _ code args => ∃ f, prog.getFunction code = some f ∧ f.params.length = args.length
  | .withOwnerEvidence _ code args =>
      ∃ f, prog.getFunction code = some f ∧ f.params.length = args.length
  | .loop_ _ code args => ∃ f, prog.getFunction code = some f ∧ f.params.length = args.length
  | .functionBoundary code args =>
      ∃ f, prog.getFunction code = some f ∧ f.params.length = args.length
  | .generateStrict code args =>
      ∃ f, prog.getFunction code = some f ∧ f.params.length = args.length
  | .closure code _ => ∃ f, prog.getFunction code = some f ∧ f.params.length = 2
  | .task code _ => ∃ f, prog.getFunction code = some f ∧ f.params.length = 2
  | .generateLazy code _ _ _ => ∃ f, prog.getFunction code = some f ∧ f.params.length = 2
  | .global name => ∃ code f, prog.getGlobal name = some code ∧
      prog.getFunction code = some f ∧ f.params.length = 0
  | .reuse _ _ _ rep _ => rep = .cell
  | .reuseWithDicts _ _ _ _ rep _ => rep = .cell
  | _ => True

/-- Structural validation of a block (every operation valid in both branches). -/
def ValidBlock (prog : Program) : Block → Prop
  | .mk instrs exit =>
      (∀ ins ∈ instrs, match ins with
        | .let_ _ op => ValidOp prog op
        | _ => True) ∧
      match exit with
      | .ret _ => True
      | .branch _ t e => ValidBlock prog t ∧ ValidBlock prog e

/-- Structural validation of a full memory IR program, matching `memory::validate_program`. -/
structure Validated (prog : Program) : Prop where
  funcsValid : ∀ p ∈ prog.functions, ValidBlock prog p.2.body
  globalsValid : ∀ g ∈ prog.globals,
    ∃ f, prog.getFunction g.2 = some f ∧ f.params.length = 0

end Flick.MemoryMachine
