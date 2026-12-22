import Prog.A157.A1574

/-- A157441: a(n) = 1331*n - 1122. -/
theorem A157441.anchor (n : ℕ) :
    A157441 (n + 1) = 1331 * (n + 1 : ℤ) - 1122 := by
  try unfold A157441
  try unfold A157441.P9900113587646556657.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
