import Prog.A156.A1568

/-- A156854: a(n) = 2025*n^2 - 3401*n + 1428. -/
theorem A156854.anchor (n : ℕ) :
    A156854 (n + 1) = 2025 * (n + 1 : ℤ) ^ 2 - 3401 * (n + 1 : ℤ) + 1428 := by
  try unfold A156854
  try unfold A156854.P1762306219276816155.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
