import Prog.A017.A0176

/-- A017627: a(n) = (12*n+8)^11. -/
theorem A017627.anchor (n : ℕ) :
    A017627 n = (12 * (n : ℤ) + 8) ^ 11 := by
  try unfold A017627
  try unfold A017627.P10120604365160563703.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
