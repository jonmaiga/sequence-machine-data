import Prog.A157.A1577

/-- A157738: a(n) = 18522n - 42. -/
theorem A157738.anchor (n : ℕ) :
    A157738 (n + 1) = 18522 * (n + 1 : ℤ) - 42 := by
  try unfold A157738
  try unfold A157738.P790782766719659964.a
  try unfold A158319
  try unfold A158319.P3522117045208799461.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals try simp (disch := omega) only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.cast_sub,
    Int.toNat_of_nonneg, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
