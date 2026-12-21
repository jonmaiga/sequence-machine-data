import Prog.A017.A0172

/-- A017230: a(n) = (9*n + 5)^10. -/
theorem A017230.anchor (n : ℕ) :
    A017230 n = (9 * (n : ℤ) + 5) ^ 10 := by
  try unfold A017230
  try unfold A017230.P1378078516428815812.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
