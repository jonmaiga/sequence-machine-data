import Prog.A017.A0173

/-- A017352: a(n) = (10*n+6)^12. -/
theorem A017352.anchor (n : ℕ) :
    A017352 n = (10 * (n : ℤ) + 6) ^ 12 := by
  try unfold A017352
  try unfold A017352.P9921407571898230062.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
