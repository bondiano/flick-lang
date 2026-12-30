import Formal.Revision.Inhabited
import FormalCert.Gen.Revision

/-!
# The replayed pairs allow some arguments

`holds` of a pair in `Gen/Revision.lean` is about the arguments that its old contract allows. Here
are some for each of them, written by hand, so none of the five is about nothing.
-/

namespace Flick.Contract.Gen.Revision

/-- The old contract of the pair allows some arguments. -/
abbrev Inputs (p : Pair) : Prop := Inhabited .exact p.old.revised.program p.old.revised.fn.toSpec

/-- The number of a name in the replay, which changes when the file is written again. -/
def number (name : String) : Name := names.idxOf name

/-- A value of the data type `d`. -/
def value (d c : String) (args : List Val) : Val :=
  .con (.data (number d) (number c) args.length) args

theorem wider.inputs : Inputs wider.pair := .of_allowed (fuel := fuel) (vals := [.int 10]) rfl

theorem unshared.inputs : Inputs unshared.pair :=
  .of_allowed (fuel := fuel) (vals := [.int 3]) rfl

theorem reordered.inputs : Inputs reordered.pair :=
  .of_allowed (fuel := fuel) (vals := [value "App.Main.Move" "Step" [.int 2], .int 2])
    (by decide +kernel)

/-- The first of the three has no name in the source. -/
theorem unnamed.inputs : Inputs unnamed.pair :=
  .of_allowed (fuel := fuel) (vals := [.int 0, .int 1, .int 1]) rfl

theorem generic.inputs : Inputs generic.pair :=
  .of_allowed (fuel := fuel)
    (vals := [value "Prelude.Option" "Some" [.bool true], value "Prelude.Option" "None" []])
    (by decide +kernel)

end Flick.Contract.Gen.Revision
