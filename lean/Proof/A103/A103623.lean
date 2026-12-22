import Prog.A103.A1036

/-- A103623: a(n) = n^9 + n^8 + n^7 + n^6 + n^5 + n^4 + n^3 + n^2 + n + 1. -/
theorem A103623.anchor (n : ℕ) :
    A103623 n = (n : ℤ) ^ 9 + (n : ℤ) ^ 8 + (n : ℤ) ^ 7 + (n : ℤ) ^ 6 + (n : ℤ) ^ 5 + (n : ℤ) ^ 4 + (n : ℤ) ^ 3 + (n : ℤ) ^ 2 + (n : ℤ) + 1 := by
  try unfold A103623
  try unfold A103623.P4185738790634728714.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
