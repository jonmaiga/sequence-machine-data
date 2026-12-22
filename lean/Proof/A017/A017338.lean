import Prog.A017.A0173

/-- A017338: a(n) = (10*n + 5)^10. -/
theorem A017338.anchor (n : ℕ) :
    A017338 n = (10 * (n : ℤ) + 5) ^ 10 := by
  try unfold A017338
  try unfold A017338.P9376505936806040305.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
