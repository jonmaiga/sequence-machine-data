import Prog.A017.A0170

/-- A017039: a(n) = (7*n + 4)^11. -/
theorem A017039.anchor (n : ℕ) :
    A017039 n = (7 * (n : ℤ) + 4) ^ 11 := by
  try unfold A017039
  try unfold A017039.P3366414254690888381.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
