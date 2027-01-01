\* A client of an upload and the one that stores it, written by hand. Nothing
\* here comes from Flick: `Shop.Client` of examples/verified-upload has to have
\* the same states and steps.
---- MODULE Upload ----
EXTENDS Naturals, FiniteSets
CONSTANT Correlate
VARIABLES phase, issued, pending, duplicate, ready
vars == <<phase, issued, pending, duplicate, ready>>

Init == /\ phase = "Sealed" /\ issued = 0 /\ pending = {}
        /\ duplicate = FALSE /\ ready = FALSE

Publish == /\ phase = "Sealed" /\ issued < 3
           /\ issued' = issued + 1 /\ phase' = "Publishing"
           /\ pending' = pending \cup {issued + 1}
           /\ UNCHANGED <<duplicate, ready>>

Reject == /\ phase = "Publishing" /\ issued \in pending
          /\ phase' = "Sealed" /\ pending' = pending \ {issued}
          /\ duplicate' = (duplicate \/ issued = 1)
          /\ UNCHANGED <<issued, ready>>

RepeatFirst == /\ duplicate /\ phase = "Publishing"
               /\ duplicate' = FALSE
               /\ phase' = IF Correlate /\ issued # 1 THEN phase ELSE "Sealed"
               /\ UNCHANGED <<issued, pending, ready>>

Cancel == /\ phase = "Publishing" /\ phase' = "Uncertain"
          /\ UNCHANGED <<issued, pending, duplicate, ready>>
Create == /\ phase = "Uncertain" /\ ~ready /\ ready' = TRUE
          /\ UNCHANGED <<phase, issued, pending, duplicate>>
Deliver == /\ phase = "Uncertain" /\ ready
           /\ phase' = "Published" /\ ready' = FALSE
           /\ pending' = pending \ {issued}
           /\ UNCHANGED <<issued, duplicate>>

Next == Publish \/ Reject \/ RepeatFirst \/ Cancel \/ Create \/ Deliver
Base == Init /\ [][Next]_vars
DeliveryOnly == Base /\ WF_vars(Deliver)
CreationOnly == Base /\ WF_vars(Create)
Responsive == DeliveryOnly /\ WF_vars(Create)
Safe == Cardinality(pending) <= 1
Resolved == (phase = "Uncertain") ~> (phase \in {"Sealed", "Published"})
====
