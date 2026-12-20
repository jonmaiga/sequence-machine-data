import Tactics.Shared.Induction

/-- Strong induction on the recursion of one of the programs when the other one has none, neither with references:
the seeds are computed, the step unfolds the recursion once and uses the induction hypothesis for the values it
needs. The facts `seeds`, `shifts` and `recursive` say what the recursion is. -/
def Tactics.recursion_induction (c : SequenceTactics.Claim) : Option String := do
  let recursion ← Tactics.Shared.Recursion.of c
  some (Tactics.Shared.induction c.sequence (c.definitions ++ ["SequenceMachineLib.memo_apply"]) recursion
    Tactics.Shared.inductionClose "")

register_sequence_tactic Tactics.recursion_induction
