import Prog.A017.A0173

/-- A017326: a(n) = (10*n + 4)^10. -/
theorem A017326.anchor (n : ℕ) :
    A017326 n = (10 * (n : ℤ) + 4) ^ 10 := by
  try unfold A017326
  try unfold A017326.P12469001974083903179.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
