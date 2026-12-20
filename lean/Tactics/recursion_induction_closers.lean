import Tactics.Shared.Closers
import Tactics.Shared.Induction

/-- As `recursion_induction`, for definitions with integer exponents or square roots: the step is closed by the
closers for these, and the seeds are normalized when there are square roots. The step of `recursion_induction`
already tries field_simp and ring_nf, so without square roots only the closer of the integer exponents is left. -/
def Tactics.recursion_induction_closers (c : SequenceTactics.Claim) : Option String := do
  let recursion ← Tactics.Shared.Recursion.of c
  let features ← Tactics.Shared.Features.of c
  let all := Tactics.Shared.closers { features with choose := false }
  let closers := if features.sqrt then all else all.dropLast
  some (Tactics.Shared.induction c.sequence (c.definitions ++ ["SequenceMachineLib.memo_apply"]) recursion
    ("first | " ++ " | ".intercalate closers) (if features.sqrt then Tactics.Shared.normalizeCloser true else ""))

register_sequence_tactic Tactics.recursion_induction_closers
