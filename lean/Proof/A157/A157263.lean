import Prog.A157.A1572

/-- A157263: a(n) = 1728*n - 1320. -/
theorem A157263.anchor (n : ℕ) :
    A157263 (n + 1) = 1728 * (n + 1 : ℤ) - 1320 := by
  try unfold A157263
  try unfold A157263.P1163589545700994818.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
