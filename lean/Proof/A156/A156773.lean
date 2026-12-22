import Prog.A156.A1567

/-- A156773: a(n) = 6561*n^2 - 9558*n + 3482. -/
theorem A156773.anchor (n : ℕ) :
    A156773 n = 6561 * (n : ℤ) ^ 2 - 9558 * (n : ℤ) + 3482 := by
  try unfold A156773
  try unfold A156773.P14721469066702585292.a
  try unfold A156677
  try unfold A156677.P17350434572551482617.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
