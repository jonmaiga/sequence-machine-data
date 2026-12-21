import Prog.A017.A0179
import Proof.Lib.RootPow

/-- A017923: Powers of sqrt(6) rounded to nearest integer. -/
theorem A017923.anchor (n : ℕ) :
    A017923 n = round (√(6 : ℝ) ^ n) := by
  simp only [A017923, A017923.P4780253269424895750.a, SequenceMachineLib.memo_apply]
  rw [SequenceProof.RootPow.sqrt_pow_rpow (by norm_num)]
  rw [SequenceProof.RootPow.roundAway_eq_round (by positivity)]
  all_goals push_cast
  all_goals rfl
