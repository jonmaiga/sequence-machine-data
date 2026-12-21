import Prog.A157.A1575

/-- A157508: a(n) = 1458*n - 18. -/
theorem A157508.anchor (n : ℕ) :
    A157508 (n + 1) = 1458 * (n + 1 : ℤ) - 18 := by
  try unfold A157508
  try unfold A157508.P10745701403918910345.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
