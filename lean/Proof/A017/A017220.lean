import Prog.A017.A0172

/-- A017220: a(n) = (9*n + 4)^12. -/
theorem A017220.anchor (n : ℕ) :
    A017220 n = (9 * (n : ℤ) + 4) ^ 12 := by
  try unfold A017220
  try unfold A017220.P17993932125366739856.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
