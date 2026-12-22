import Prog.A017.A0174

/-- A017458: a(n) = (11*n + 5)^10. -/
theorem A017458.anchor (n : ℕ) :
    A017458 n = (11 * (n : ℤ) + 5) ^ 10 := by
  try unfold A017458
  try unfold A017458.P11035177470371748057.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
