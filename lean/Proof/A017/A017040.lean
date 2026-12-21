import Prog.A017.A0170

/-- A017040: a(n) = (7*n + 4)^12. -/
theorem A017040.anchor (n : ℕ) :
    A017040 n = (7 * (n : ℤ) + 4) ^ 12 := by
  try unfold A017040
  try unfold A017040.P7044242320861836506.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
