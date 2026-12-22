import Prog.A157.A1573

/-- A157370: a(n) = 2401*n^2 - 3822*n + 1520. -/
theorem A157370.anchor (n : ℕ) :
    A157370 (n + 1) = 2401 * (n + 1 : ℤ) ^ 2 - 3822 * (n + 1 : ℤ) + 1520 := by
  try unfold A157370
  try unfold A157370.P11118399267548384530.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
