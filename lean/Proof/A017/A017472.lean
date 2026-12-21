import Prog.A017.A0174

/-- A017472: a(n) = (11*n + 6)^12. -/
theorem A017472.anchor (n : ℕ) :
    A017472 n = (11 * (n : ℤ) + 6) ^ 12 := by
  try unfold A017472
  try unfold A017472.P4520237739389032439.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
