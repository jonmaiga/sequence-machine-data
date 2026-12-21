import Prog.A017.A0175

/-- A017590: a(n) = (12*n + 5)^10. -/
theorem A017590.anchor (n : ℕ) :
    A017590 n = (12 * (n : ℤ) + 5) ^ 10 := by
  try unfold A017590
  try unfold A017590.P8338392382083469832.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
