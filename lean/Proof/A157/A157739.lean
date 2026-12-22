import Prog.A157.A1577

/-- A157739: a(n) = 388962*n^2 - 1764*n + 1. -/
theorem A157739.anchor (n : ℕ) :
    A157739 (n + 1) = 388962 * (n + 1 : ℤ) ^ 2 - 1764 * (n + 1 : ℤ) + 1 := by
  try unfold A157739
  try unfold A157739.P2552013654737498011.a
  try unfold A158319
  try unfold A158319.P3522117045208799461.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals try simp (disch := omega) only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.cast_sub,
    Int.toNat_of_nonneg, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
