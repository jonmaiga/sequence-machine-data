import Prog.A158.A1587

/-- A158770: a(n) = 1521*n^2 - 39. -/
theorem A158770.anchor (n : ℕ) :
    A158770 (n + 1) = 1521 * (n + 1 : ℤ) ^ 2 - 39 := by
  try unfold A158770
  try unfold A158770.P1523048583039770726.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
