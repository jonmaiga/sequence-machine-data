import Prog.A017.A0176

/-- A017638: a(n) = (12*n + 9)^10. -/
theorem A017638.anchor (n : ℕ) :
    A017638 n = (12 * (n : ℤ) + 9) ^ 10 := by
  try unfold A017638
  try unfold A017638.P16213751416770948436.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
