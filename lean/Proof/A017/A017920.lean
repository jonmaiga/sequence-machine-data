import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017920: Powers of sqrt(5) rounded to nearest integer. -/
theorem A017920.anchor (n : ℕ) :
    A017920 n = round (√(5 : ℝ) ^ n) := by
  simp only [A017920, A017920.P15956833670751895637.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.sqrt_pow_rpow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
