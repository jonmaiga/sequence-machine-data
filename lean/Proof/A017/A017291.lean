import Prog.A017.A0172

/-- A017291: a(n) = (10*n + 1)^11. -/
theorem A017291.anchor (n : ℕ) :
    A017291 n = (10 * (n : ℤ) + 1) ^ 11 := by
  try unfold A017291
  try unfold A017291.P6114010945205990617.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
