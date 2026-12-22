import Prog.A157.A1573

/-- A157375: a(n) = 2401*n^2 - 980*n + 99. -/
theorem A157375.anchor (n : ℕ) :
    A157375 (n + 1) = 2401 * (n + 1 : ℤ) ^ 2 - 980 * (n + 1 : ℤ) + 99 := by
  try unfold A157375
  try unfold A157375.P14757936349599132114.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
