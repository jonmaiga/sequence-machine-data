import Prog.A156.A1568

/-- A156853: a(n) = 2025*n^2 - 649*n + 52. -/
theorem A156853.anchor (n : ℕ) :
    A156853 (n + 1) = 2025 * (n + 1 : ℤ) ^ 2 - 649 * (n + 1 : ℤ) + 52 := by
  try unfold A156853
  try unfold A156853.P18222603699579681643.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
