import Prog.A157.A1575

/-- A157505: a(n) = 1458*n + 18. -/
theorem A157505.anchor (n : ℕ) :
    A157505 (n + 1) = 1458 * (n + 1 : ℤ) + 18 := by
  try unfold A157505
  try unfold A157505.P7401551204134828475.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
