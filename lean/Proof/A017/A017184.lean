import Prog.A017.A0171

/-- A017184: a(n) = (9n+1)^12. -/
theorem A017184.anchor (n : ℕ) :
    A017184 n = (9 * (n : ℤ) + 1) ^ 12 := by
  try unfold A017184
  try unfold A017184.P3084750766713751135.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
