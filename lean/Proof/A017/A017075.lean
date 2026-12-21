import Prog.A017.A0170

/-- A017075: a(n) = (8*n)^11. -/
theorem A017075.anchor (n : ℕ) :
    A017075 n = (8 * (n : ℤ)) ^ 11 := by
  try unfold A017075
  try unfold A017075.P8178296327380517015.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
