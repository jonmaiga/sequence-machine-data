import Prog.A017.A0173

/-- A017351: a(n) = (10*n + 6)^11. -/
theorem A017351.anchor (n : ℕ) :
    A017351 n = (10 * (n : ℤ) + 6) ^ 11 := by
  try unfold A017351
  try unfold A017351.P11669017296583941672.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
