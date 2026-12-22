import Prog.A017.A0173

/-- A017339: a(n) = (10*n + 5)^11. -/
theorem A017339.anchor (n : ℕ) :
    A017339 n = (10 * (n : ℤ) + 5) ^ 11 := by
  try unfold A017339
  try unfold A017339.P3837440317975005162.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
