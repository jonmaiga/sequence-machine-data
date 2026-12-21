import Prog.A272.A2721

/-- A272127: a(n) = 1680*n^4 - 168*n^2 + 128*n + 1. -/
theorem A272127.anchor (n : ℕ) :
    A272127 n = 1680 * (n : ℤ) ^ 4 - 168 * (n : ℤ) ^ 2 + 128 * (n : ℤ) + 1 := by
  try unfold A272127
  try unfold A272127.P3446953100569873930.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
