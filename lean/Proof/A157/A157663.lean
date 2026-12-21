import Prog.A157.A1576

/-- A157663: a(n) = 8000*n + 40. -/
theorem A157663.anchor (n : ℕ) :
    A157663 (n + 1) = 8000 * (n + 1 : ℤ) + 40 := by
  try unfold A157663
  try unfold A157663.P10223439483150564571.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
