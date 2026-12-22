import Prog.A017.A0173

/-- A017314: a(n) = (10*n + 3)^10. -/
theorem A017314.anchor (n : ℕ) :
    A017314 n = (10 * (n : ℤ) + 3) ^ 10 := by
  try unfold A017314
  try unfold A017314.P16940061504918582592.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
