import Prog.A017.A0176

/-- A017604: a(n) = (12*n + 6)^12. -/
theorem A017604.anchor (n : ℕ) :
    A017604 n = (12 * (n : ℤ) + 6) ^ 12 := by
  try unfold A017604
  try unfold A017604.P13495970626401476982.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
