import Prog.A017.A0170

/-- A017052: a(n) = (7*n + 5)^12. -/
theorem A017052.anchor (n : ℕ) :
    A017052 n = (7 * (n : ℤ) + 5) ^ 12 := by
  try unfold A017052
  try unfold A017052.P6011845324725301027.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
