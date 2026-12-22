import Prog.A017.A0172

/-- A017218: a(n) = (9*n + 4)^10. -/
theorem A017218.anchor (n : ℕ) :
    A017218 n = (9 * (n : ℤ) + 4) ^ 10 := by
  try unfold A017218
  try unfold A017218.P10762849831176183128.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
