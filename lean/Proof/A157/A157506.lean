import Prog.A157.A1575

/-- A157506: a(n) = 13122*n^2 + 324*n + 1. -/
theorem A157506.anchor (n : ℕ) :
    A157506 (n + 1) = 13122 * (n + 1 : ℤ) ^ 2 + 324 * (n + 1 : ℤ) + 1 := by
  try unfold A157506
  try unfold A157506.P6480296382883001663.a
  try unfold A158123
  try unfold A158123.P7632629272765465271.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals try simp (disch := omega) only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.cast_sub,
    Int.toNat_of_nonneg, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
