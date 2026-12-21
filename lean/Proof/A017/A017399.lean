import Prog.A017.A0173

/-- A017399: a(n) = (11*n)^11. -/
theorem A017399.anchor (n : ℕ) :
    A017399 n = (11 * (n : ℤ)) ^ 11 := by
  try unfold A017399
  try unfold A017399.P14218764027481251401.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
