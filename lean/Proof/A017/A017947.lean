import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017947: Powers of sqrt(14) rounded to nearest integer. -/
theorem A017947.anchor (n : ℕ) :
    A017947 n = round (√(14 : ℝ) ^ n) := by
  simp only [A017947, A017947.P32567246775280054.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
