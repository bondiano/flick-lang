import Formal.FlatHeap.Layout
import Formal.FlatHeap.CBytes
import Formal.FlatHeap.CStruct
import Formal.FlatHeap.Sim
import Formal.FlatHeap.CStructSim
import Formal.FlatHeap.FlatListRef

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
  and field projection reads back the Reference field;
- `Formal.FlatHeap.ItemWords`: the words of lists that keep the fields of their
  items side by side;
- `Formal.FlatHeap.FlatList`: the operations on such lists, with no string
  allocations;
- `Formal.FlatHeap.Counts`, `Formal.FlatHeap.CountSteps`: the count of every
  object is the number of pointers to it (`Counted`), and the steps operations
  consist of keep it so;
- `Formal.FlatHeap.Data`: the immutable data a value stands for (`view`), the
  same for a flat list and an ordinary one;
- `Formal.FlatHeap.FlatListSim`, `FlatListBox`, `FlatListEdits`, `FlatListPut`,
  `FlatListLend`, `FlatListAppend`: each operation on lists keeps the counts
  exact and the data of everyone else, and gives the right list or item;
- `Formal.FlatHeap.FlatListRef`: the same in terms of the ordinary lists of the
  Reference (`Means`).
-/
