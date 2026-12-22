import Prog.A017.A0174

/-- A017460: a(n) = (11*n + 5)^12. -/
theorem A017460.anchor (n : ℕ) :
    A017460 n = (11 * (n : ℤ) + 5) ^ 12 := by
  try unfold A017460
  try unfold A017460.P1289864845941457658.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
