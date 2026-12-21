import Prog.A017.A0170

/-- A017064: a(n) = (7*n+6)^12. -/
theorem A017064.anchor (n : ℕ) :
    A017064 n = (7 * (n : ℤ) + 6) ^ 12 := by
  try unfold A017064
  try unfold A017064.P15949228150837759160.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
