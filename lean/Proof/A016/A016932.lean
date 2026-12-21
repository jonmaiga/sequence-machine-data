import Prog.A016.A0169

/-- A016932: a(n) = (6*n + 1)^12. -/
theorem A016932.anchor (n : ℕ) :
    A016932 n = (6 * (n : ℤ) + 1) ^ 12 := by
  try unfold A016932
  try unfold A016932.P3913389668168339981.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
