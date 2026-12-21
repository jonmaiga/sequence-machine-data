import Prog.A243.A2431

/-- A243130: a(n) = 1024*n^10 - 2304*n^8 + 1792*n^6 - 560*n^4 + 60*n^2 - 1. -/
theorem A243130.anchor (n : ℕ) :
    A243130 n = 1024 * (n : ℤ) ^ 10 - 2304 * (n : ℤ) ^ 8 + 1792 * (n : ℤ) ^ 6 - 560 * (n : ℤ) ^ 4 + 60 * (n : ℤ) ^ 2 - 1 := by
  try unfold A243130
  try unfold A243130.P9855249893936968093.a
  try unfold A144139
  try unfold A144139.P1469581140721025765.a
  try unfold A242850
  try unfold A242850.P13574474704742039646.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
