import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017926: Powers of sqrt(7) rounded to nearest integer. -/
theorem A017926.anchor (n : ℕ) :
    A017926 n = round (√(7 : ℝ) ^ n) := by
  simp only [A017926, A017926.P13722127793896628655.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.sqrt_pow_rpow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
