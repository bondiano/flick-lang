import Formal.Simulation.Upload.Faults

/-!
# The axioms of the simulation theorems

Imported by `Formal.Axioms` so `lake build --wfail` verifies every
`#guard_msgs` pin.
-/

/-- info: 'Flick.Simulation.Simulates.traces' does not depend on any axioms -/
#guard_msgs in
#print axioms Flick.Simulation.Simulates.traces

/-- info: 'Flick.Simulation.Simulates.always' does not depend on any axioms -/
#guard_msgs in
#print axioms Flick.Simulation.Simulates.always

/-- info: 'Flick.Simulation.Simulates.beside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Simulation.Simulates.beside

/-- info: 'Flick.Simulation.seen_again' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Simulation.seen_again

/-- info: 'Flick.Simulation.fair_of' does not depend on any axioms -/
#guard_msgs in
#print axioms Flick.Simulation.fair_of

/-- info: 'Flick.Simulation.Simulates.leads_to' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Simulation.Simulates.leads_to

/-- info: 'Flick.Simulation.silent_simulates' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Simulation.silent_simulates

/-- info: 'Flick.Simulation.hidden_for_ever' does not depend on any axioms -/
#guard_msgs in
#print axioms Flick.Simulation.hidden_for_ever

/-- info: 'Flick.Simulation.Upload.follows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Simulation.Upload.follows

/-- info: 'Flick.Simulation.Upload.uploader_bytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Simulation.Upload.uploader_bytes

/-- info: 'Flick.Simulation.Upload.goes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Flick.Simulation.Upload.goes

/-- info: 'Flick.Simulation.Upload.may_give_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Simulation.Upload.may_give_up

/-- info: 'Flick.Simulation.Upload.may_look' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Simulation.Upload.may_look

/-- info: 'Flick.Simulation.Upload.late_rename' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Simulation.Upload.late_rename

/-- info: 'Flick.Simulation.Upload.early_answer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Simulation.Upload.early_answer

/-- info: 'Flick.Simulation.Upload.any_answer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Simulation.Upload.any_answer

/-- info: 'Flick.Simulation.Upload.wrong_name' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Simulation.Upload.wrong_name

/-- info: 'Flick.Simulation.Upload.hasty_command' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Simulation.Upload.hasty_command

/-- info: 'Flick.Simulation.Upload.two_ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Simulation.Upload.two_ends

/-- info: 'Flick.Simulation.Upload.silent_retry_follows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Simulation.Upload.silent_retry_follows

/-- info: 'Flick.Simulation.Upload.silent_retry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Flick.Simulation.Upload.silent_retry
