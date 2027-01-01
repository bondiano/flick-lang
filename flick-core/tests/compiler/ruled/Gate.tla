\* A gate and two letters, written by hand. Nothing here comes from Flick:
\* systems/Turns.fl has to have the same states and steps.
---- MODULE Gate ----
VARIABLES open, first, second, said
vars == <<open, first, second, said>>

Init == /\ open = FALSE /\ first = FALSE /\ second = FALSE
        /\ said = FALSE

Flip == /\ open' = ~open
        /\ UNCHANGED <<first, second, said>>

\* The first letter goes once. Of the second one another copy may follow, and
\* somebody sees each of them go.
Send(letter) == /\ open
                /\ \/ /\ letter = "first" /\ ~first /\ first' = TRUE
                      /\ UNCHANGED <<second, said>>
                   \/ /\ letter = "second" /\ second' = TRUE /\ said' = ~said
                      /\ UNCHANGED first
                /\ UNCHANGED open

Report == /\ said' = ~said
          /\ UNCHANGED <<open, first, second>>
Rest == UNCHANGED vars

Next == Flip \/ (\E letter \in {"first", "second"} : Send(letter)) \/ Report \/ Rest
Any == Send("first") \/ Send("second")
Base == Init /\ [][Next]_vars

FirstAlone == Base /\ WF_vars(Send("first"))
Weak == Base /\ WF_vars(Flip) /\ WF_vars(Send("first"))
Strong == Base /\ WF_vars(Flip) /\ SF_vars(Send("first"))
Family == Base /\ WF_vars(Flip) /\ SF_vars(Any)
Each == Base /\ WF_vars(Flip) /\ \A letter \in {"first", "second"} : SF_vars(Send(letter))
Reports == Base /\ SF_vars(Report)
Rests == Base /\ SF_vars(Rest)

Sent == <>first
====
