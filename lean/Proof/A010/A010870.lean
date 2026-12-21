import Prog.A010.A0108

/-- A010870: Constant sequence: a(n) = 31. -/
theorem A010870.anchor (n : ℕ) :
    A010870 n = 31 := by
  try unfold A010870
  try unfold A010870.P6327781981776291818.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
