import Prog.A017.A0175

/-- A017568: a(n) = (12*n + 3)^12. -/
theorem A017568.anchor (n : ℕ) :
    A017568 n = (12 * (n : ℤ) + 3) ^ 12 := by
  try unfold A017568
  try unfold A017568.P1924041681347918627.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
