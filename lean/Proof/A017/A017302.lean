import Prog.A017.A0173

/-- A017302: a(n) = (10*n + 2)^10. -/
theorem A017302.anchor (n : ℕ) :
    A017302 n = (10 * (n : ℤ) + 2) ^ 10 := by
  try unfold A017302
  try unfold A017302.P8077548078838105756.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
