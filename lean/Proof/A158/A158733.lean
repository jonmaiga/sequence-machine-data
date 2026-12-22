import Prog.A158.A1587

/-- A158733: a(n) = 1225*n^2 + 35. -/
theorem A158733.anchor (n : ℕ) :
    A158733 n = 1225 * (n : ℤ) ^ 2 + 35 := by
  try unfold A158733
  try unfold A158733.P9155762737248649869.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
