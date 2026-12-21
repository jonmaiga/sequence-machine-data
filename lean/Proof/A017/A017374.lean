import Prog.A017.A0173

/-- A017374: a(n) = (10*n + 8)^10. -/
theorem A017374.anchor (n : ℕ) :
    A017374 n = (10 * (n : ℤ) + 8) ^ 10 := by
  try unfold A017374
  try unfold A017374.P1053202739355033500.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
