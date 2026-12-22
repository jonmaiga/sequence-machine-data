import Prog.A158.A1587

/-- A158731: a(n) = 1156*n^2 + 34. -/
theorem A158731.anchor (n : ℕ) :
    A158731 n = 1156 * (n : ℤ) ^ 2 + 34 := by
  try unfold A158731
  try unfold A158731.P7583583914137398169.a
  try unfold A158586
  try unfold A158586.P14210663653100296572.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
