import Prog.A156.A1567

/-- A156774: a(n) = 6561*n^2 - 3564*n + 485. -/
theorem A156774.anchor (n : ℕ) :
    A156774 n = 6561 * (n : ℤ) ^ 2 - 3564 * (n : ℤ) + 485 := by
  try unfold A156774
  try unfold A156774.P1723659585145494751.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
