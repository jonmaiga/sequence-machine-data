import Prog.A017.A0173

/-- A017350: a(n) = (10*n + 6)^10. -/
theorem A017350.anchor (n : ℕ) :
    A017350 n = (10 * (n : ℤ) + 6) ^ 10 := by
  try unfold A017350
  try unfold A017350.P911482993422056882.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
