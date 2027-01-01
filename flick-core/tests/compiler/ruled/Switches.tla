\* Two switches that stay on and somebody who looks, written by hand. Nothing
\* here comes from Flick: the lamp of systems.rs has to have the same states and
\* steps.
---- MODULE Switches ----
\* whether it is over when both are on
CONSTANT End
VARIABLES left, right, said
vars == <<left, right, said>>

Init == left = FALSE /\ right = FALSE /\ said = FALSE

Left == ~left /\ left' = TRUE /\ UNCHANGED <<right, said>>
Right == ~right /\ right' = TRUE /\ UNCHANGED <<left, said>>
Look == said' = ~said /\ UNCHANGED <<left, right>>

Next == Left \/ Right \/ Look
Base == Init /\ [][Next]_vars

\* a look leads nowhere
GoesOn == ENABLED (Left \/ Right) \/ (End /\ left /\ right)
====
