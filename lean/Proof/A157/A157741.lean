import Prog.A157.A1577

/-- A157741: a(n) = 388962*n^2 + 1764*n + 1. -/
theorem A157741.anchor (n : ℕ) :
    A157741 (n + 1) = 388962 * (n + 1 : ℤ) ^ 2 + 1764 * (n + 1 : ℤ) + 1 := by
  try unfold A157741
  try unfold A157741.P13625461882730976066.a
  try unfold A158322
  try unfold A158322.P9669721433400368136.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals try simp (disch := omega) only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.cast_sub,
    Int.toNat_of_nonneg, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
