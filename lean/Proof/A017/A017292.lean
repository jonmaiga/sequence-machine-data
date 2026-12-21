import Prog.A017.A0172

/-- A017292: a(n) = (10*n + 1)^12. -/
theorem A017292.anchor (n : ℕ) :
    A017292 n = (10 * (n : ℤ) + 1) ^ 12 := by
  try unfold A017292
  try unfold A017292.P9017339593725300508.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
