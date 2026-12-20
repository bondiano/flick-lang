import Formal.CapabilitiesSound

/-!
# The axioms of the storage capability theorems

Imported by `Formal.Axioms` so `lake build --wfail` verifies every
`#guard_msgs` pin.
-/

/-- info: 'Flick.Capabilities.sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Capabilities.sound

/-- info: 'Flick.Capabilities.closed_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Capabilities.closed_sound

/-- info: 'Flick.Capabilities.forged_contract_unsound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Capabilities.forged_contract_unsound

/-- info: 'Flick.Capabilities.Shareable.sendable' does not depend on any axioms -/
#guard_msgs in
#print axioms Flick.Capabilities.Shareable.sendable

/-- info: 'Flick.Capabilities.Frozen.sendable' does not depend on any axioms -/
#guard_msgs in
#print axioms Flick.Capabilities.Frozen.sendable

/-- info: 'Flick.Capabilities.Frozen.shareable_of_dup' does not depend on any axioms -/
#guard_msgs in
#print axioms Flick.Capabilities.Frozen.shareable_of_dup
