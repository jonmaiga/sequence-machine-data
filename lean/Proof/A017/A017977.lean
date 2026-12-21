import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017977: Powers of sqrt(24) rounded to nearest integer. -/
theorem A017977.anchor (n : ℕ) :
    A017977 n = round (√(24 : ℝ) ^ n) := by
  simp only [A017977, A017977.P6768353009805850750.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
