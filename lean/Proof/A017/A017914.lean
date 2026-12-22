import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017914: Powers of sqrt(3) rounded to nearest integer. -/
theorem A017914.anchor (n : ℕ) :
    A017914 n = round (√(3 : ℝ) ^ n) := by
  simp only [A017914, A017914.P3352247530673536423.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.sqrt_pow_rpow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
