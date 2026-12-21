import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017941: Powers of sqrt(12) rounded to nearest integer. -/
theorem A017941.anchor (n : ℕ) :
    A017941 n = round (√(12 : ℝ) ^ n) := by
  simp only [A017941, A017941.P6984830912706819860.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
