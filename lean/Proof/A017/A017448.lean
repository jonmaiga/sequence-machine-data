import Prog.A017.A0174

/-- A017448: a(n) = (11*n + 4)^12. -/
theorem A017448.anchor (n : ℕ) :
    A017448 n = (11 * (n : ℤ) + 4) ^ 12 := by
  try unfold A017448
  try unfold A017448.P16007614783257818700.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
