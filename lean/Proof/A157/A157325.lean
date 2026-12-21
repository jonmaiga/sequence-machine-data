import Prog.A157.A1573

/-- A157325: a(n) = 1728*n + 24. -/
theorem A157325.anchor (n : ℕ) :
    A157325 (n + 1) = 1728 * (n + 1 : ℤ) + 24 := by
  try unfold A157325
  try unfold A157325.P261780219715092031.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
