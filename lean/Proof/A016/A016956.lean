import Prog.A016.A0169

/-- A016956: a(n) = (6*n + 3)^12. -/
theorem A016956.anchor (n : ℕ) :
    A016956 n = (6 * (n : ℤ) + 3) ^ 12 := by
  try unfold A016956
  try unfold A016956.P7790706444920548473.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
