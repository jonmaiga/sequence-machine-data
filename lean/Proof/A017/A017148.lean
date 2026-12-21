import Prog.A017.A0171

/-- A017148: a(n) = (8*n+6)^12. -/
theorem A017148.anchor (n : ℕ) :
    A017148 n = (8 * (n : ℤ) + 6) ^ 12 := by
  try unfold A017148
  try unfold A017148.P17657978306751668288.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
