prelude
import Expected
import Proof.Arith
import Proof.Numeric
import Proof.ValueRead
import Proof.ValueMake
import Proof.ValuePack

namespace Proof

open Trusted.MirAst Trusted.MirSemantics

theorem values : Spec.Values Captured.program :=
  let r := ValueRead.reads
  ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, ValueMake.make,
   ValueMake.constants.1, ValueMake.constants.2.1, ValueMake.constants.2.2.1,
   ValueMake.constants.2.2.2, ValueMake.val_bool, ValueMake.val_int, ValuePack.low.1,
   ValuePack.low.2, ValuePack.pairs.1, ValuePack.pairs.2, ValuePack.nominal,
   r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.2.1,
   r.2.2.2.2.2.2.2.2.2.2⟩

theorem bodies : ∀ (defId : DefId) (body : Body),
    Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body →
    BodyVerified Captured.program defId body (Spec.specs.safety body.identity) := by
  intro defId body found
  match defId with
  | 0 => cases Option.some.inj found; exact Numeric.verified0
  | 1 => cases Option.some.inj found; exact Numeric.verified1
  | 2 => cases Option.some.inj found; exact Numeric.verified2
  | 3 => cases Option.some.inj found; exact ValueRead.verified3
  | 4 => cases Option.some.inj found; exact ValueRead.verified4
  | 5 => cases Option.some.inj found; exact ValueRead.verified5
  | 6 => cases Option.some.inj found; exact ValueRead.verified6
  | 7 => cases Option.some.inj found; exact ValueRead.verified7
  | 8 => cases Option.some.inj found; exact ValueRead.verified8
  | 9 => cases Option.some.inj found; exact ValueMake.verified9
  | 10 => cases Option.some.inj found; exact ValueMake.verified10
  | 11 => cases Option.some.inj found; exact ValueMake.verified11
  | 12 => cases Option.some.inj found; exact ValueMake.verified12
  | 13 => cases Option.some.inj found; exact ValueMake.verified13
  | 14 => cases Option.some.inj found; exact ValueMake.verified14
  | 15 => cases Option.some.inj found; exact ValueMake.verified15
  | 16 => cases Option.some.inj found; exact ValuePack.verified16
  | 17 => cases Option.some.inj found; exact ValuePack.verified17
  | 18 => cases Option.some.inj found; exact ValuePack.verified18
  | 19 => cases Option.some.inj found; exact ValuePack.verified19
  | 20 => cases Option.some.inj found; exact ValuePack.verified20
  | 21 => cases Option.some.inj found; exact ValueRead.verified21
  | 22 => cases Option.some.inj found; exact ValueRead.verified22
  | 23 => cases Option.some.inj found; exact ValueRead.verified23
  | 24 => cases Option.some.inj found; exact ValueRead.verified24
  | 25 => cases Option.some.inj found; exact ValueRead.verified25
  | _ + 26 => cases found

theorem verify : Expected.claim :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, bodies,
   ⟨Numeric.ops.1, Numeric.ops.2.1, Numeric.ops.2.2, values, Arith.reversible⟩⟩


end Proof
