import Prog.A017.A0173

/-- A017315: a(n) = (10*n + 3)^11. -/
theorem A017315.anchor (n : ℕ) :
    A017315 n = (10 * (n : ℤ) + 3) ^ 11 := by
  try unfold A017315
  try unfold A017315.P4317374705680118716.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
