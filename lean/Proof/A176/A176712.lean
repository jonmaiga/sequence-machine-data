import Prog.A176.A1767

/-- A176712: a(n) = 16*n^4 + 256*n^3 + 1160*n^2 + 1088*n + 285. -/
theorem A176712.anchor (n : ℕ) :
    A176712 n = 16 * (n : ℤ) ^ 4 + 256 * (n : ℤ) ^ 3 + 1160 * (n : ℤ) ^ 2 + 1088 * (n : ℤ) + 285 := by
  try unfold A176712
  try unfold A176712.P16307951482386926317.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
