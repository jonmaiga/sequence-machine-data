import Prog.A017.A0170

/-- A017076: a(n) = (8*n)^12. -/
theorem A017076.anchor (n : ℕ) :
    A017076 n = (8 * (n : ℤ)) ^ 12 := by
  try unfold A017076
  try unfold A017076.P6098730240064294344.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
