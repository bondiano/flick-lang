import Formal.FlatHeap.Layout
import Formal.FlatHeap.Sim

/-!
# Flat Engine Heap Formalization (`Formal.FlatHeap`)

Umbrella module re-exporting:
- `Formal.FlatHeap.Layout`: 8-byte NaN-boxed `FlatVal` encoding & tag injectivity,
  interned `TagId`/`FieldId`/`ShapeId` tables, `FlatHeap` compact 2-word headers
  and inline slots, and zero-string-allocation proofs for hot-path operations;
- `Formal.FlatHeap.Sim`: `FlatSim` simulation relation between `FlatHeap` and
  Reference `MemoryMachine.Heap`, kernel operation preservation (`constructTagged`,
  `allocRecordShaped`, `allocClosure`, `dupVal`), and register bytecode step/run
  refinement (`flatBytecode_step_refines`, `flatBytecode_run_refines`).
-/
