import Prog.A158.A1587

/-- A158768: a(n) = 1521*n^2 + 39. -/
theorem A158768.anchor (n : ℕ) :
    A158768 n = 1521 * (n : ℤ) ^ 2 + 39 := by
  try unfold A158768
  try unfold A158768.P10122901569493662178.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
