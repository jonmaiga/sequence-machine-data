import Prog.A157.A1576

/-- A157660: a(n) = 8000*n - 40. -/
theorem A157660.anchor (n : ℕ) :
    A157660 (n + 1) = 8000 * (n + 1 : ℤ) - 40 := by
  try unfold A157660
  try unfold A157660.P16288597195149285976.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
