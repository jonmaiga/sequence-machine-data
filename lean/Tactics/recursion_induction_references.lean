import Tactics.Shared.Closers
import Tactics.Shared.Induction

/-- As `recursion_induction`, for programs with references: the simps unfold the referenced sequences too, as
`unfold_references` does, and the step has its closers. Not when a referenced sequence is a recursion itself. -/
def Tactics.recursion_induction_references (c : SequenceTactics.Claim) : Option String := do
  let recursion ← Tactics.Shared.Recursion.of c
  let features ← Tactics.Shared.Features.of c
  some (Tactics.Shared.induction c.sequence (c.definitions ++ c.references ++ ["SequenceMachineLib.memo_apply"]) recursion
    (Tactics.Shared.inductionClose ++ " | " ++ " | ".intercalate (Tactics.Shared.closers features))
    (Tactics.Shared.normalizeCloser features.sqrt))

register_sequence_tactic Tactics.recursion_induction_references
