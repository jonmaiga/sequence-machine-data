import Prog.A157.A1577

/-- A157740: a(n) = 18522*n + 42. -/
theorem A157740.anchor (n : ℕ) :
    A157740 (n + 1) = 18522 * (n + 1 : ℤ) + 42 := by
  try unfold A157740
  try unfold A157740.P16474577948140217042.a
  try unfold A158322
  try unfold A158322.P9669721433400368136.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals try simp (disch := omega) only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.cast_sub,
    Int.toNat_of_nonneg, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
