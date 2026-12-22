import Prog.A010.A0108

/-- A010852: Constant sequence: a(n) = 13. -/
theorem A010852.anchor (n : ℕ) :
    A010852 n = 13 := by
  try unfold A010852
  try unfold A010852.P9478985010094264671.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
