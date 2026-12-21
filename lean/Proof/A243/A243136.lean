import Prog.A243.A2431

/-- A243136: a(n) = 512*n^10 - 1280*n^8 + 1120*n^6 - 400*n^4 + 50*n^2 - 1. -/
theorem A243136.anchor (n : ℕ) :
    A243136 n = 512 * (n : ℤ) ^ 10 - 1280 * (n : ℤ) ^ 8 + 1120 * (n : ℤ) ^ 6 - 400 * (n : ℤ) ^ 4 + 50 * (n : ℤ) ^ 2 - 1 := by
  try unfold A243136
  try unfold A243136.P3137250249204498887.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
