import Prog.A017.A0172

/-- A017254: a(n) = (9*n + 7)^10. -/
theorem A017254.anchor (n : ℕ) :
    A017254 n = (9 * (n : ℤ) + 7) ^ 10 := by
  try unfold A017254
  try unfold A017254.P9313407988007308605.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
