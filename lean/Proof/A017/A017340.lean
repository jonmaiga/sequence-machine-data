import Prog.A017.A0173

/-- A017340: a(n) = (10*n + 5)^12. -/
theorem A017340.anchor (n : ℕ) :
    A017340 n = (10 * (n : ℤ) + 5) ^ 12 := by
  try unfold A017340
  try unfold A017340.P5436829872124700757.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
