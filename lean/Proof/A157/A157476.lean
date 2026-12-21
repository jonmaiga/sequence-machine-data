import Prog.A157.A1574

/-- A157476: a(n) = 2048n^2 + 128n + 1. -/
theorem A157476.anchor (n : ℕ) :
    A157476 (n + 1) = 2048 * (n + 1 : ℤ) ^ 2 + 128 * (n + 1 : ℤ) + 1 := by
  try unfold A157476
  try unfold A157476.P10288451093754062275.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
