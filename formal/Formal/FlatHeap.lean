import Formal.FlatHeap.Layout
import Formal.FlatHeap.CBytes
import Formal.FlatHeap.CStruct
import Formal.FlatHeap.Sim
import Formal.FlatHeap.CStructSim

/-!
# Flat Engine Heap Formalization (`Formal.FlatHeap`)

Umbrella module re-exporting:
- `Formal.FlatHeap.Layout`: 8-byte NaN-boxed `FlatVal` encoding & tag injectivity,
  interned `TagId`/`FieldId`/`ShapeId` tables, `FlatHeap` compact 2-word headers
  and inline slots, and zero-string-allocation proofs for hot-path operations;
- `Formal.FlatHeap.Sim`: `FlatSim` simulation relation between `FlatHeap` and
  Reference `MemoryMachine.Heap`, kernel operation preservation (`constructTagged`,
  `allocRecordShaped`, `allocClosure`, `dupVal`), and register bytecode step/run
  refinement (`flatBytecode_step_refines`, `flatBytecode_run_refines`);
- `Formal.FlatHeap.CBytes`: little-endian and two's complement byte encodings,
  per-`CField` scalar round trips, and byte placement (`readAt`/`writeAt`);
- `Formal.FlatHeap.CStruct`: plain-data C struct payloads (`cField`,
  `constructCStruct`), and field-wise reading that ignores padding;
- `Formal.FlatHeap.CStructSim`: C struct construction preserves `FlatSim`,
  and field projection reads back the Reference field.
-/
