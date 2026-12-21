import Prog.A017.A0173

/-- A017388: a(n) = (10*n + 9)^12. -/
theorem A017388.anchor (n : ℕ) :
    A017388 n = (10 * (n : ℤ) + 9) ^ 12 := by
  try unfold A017388
  try unfold A017388.P11711712351144770053.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
