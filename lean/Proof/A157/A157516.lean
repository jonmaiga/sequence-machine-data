import Prog.A157.A1575

/-- A157516: a(n) = 5000*n^2 - 200*n + 1. -/
theorem A157516.anchor (n : ℕ) :
    A157516 (n + 1) = 5000 * (n + 1 : ℤ) ^ 2 - 200 * (n + 1 : ℤ) + 1 := by
  try unfold A157516
  try unfold A157516.P9006486574421224165.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
