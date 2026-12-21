import Prog.A016.A0168

/-- A016896: a(n) = (5*n + 3)^12. -/
theorem A016896.anchor (n : ℕ) :
    A016896 n = (5 * (n : ℤ) + 3) ^ 12 := by
  try unfold A016896
  try unfold A016896.P9573822067492498282.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
