import Prog.A157.A1575

/-- A157511: a(n) = 5000*n^2 + 200*n + 1. -/
theorem A157511.anchor (n : ℕ) :
    A157511 (n + 1) = 5000 * (n + 1 : ℤ) ^ 2 + 200 * (n + 1 : ℤ) + 1 := by
  try unfold A157511
  try unfold A157511.P14381470877956374521.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
