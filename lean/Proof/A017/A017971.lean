import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017971: Powers of sqrt(22) rounded to nearest integer. -/
theorem A017971.anchor (n : ℕ) :
    A017971 n = round (√(22 : ℝ) ^ n) := by
  simp only [A017971, A017971.P4030443112695631511.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
