import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017962: Powers of sqrt(19) rounded to nearest integer. -/
theorem A017962.anchor (n : ℕ) :
    A017962 n = round (√(19 : ℝ) ^ n) := by
  simp only [A017962, A017962.P18158187199415792782.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
