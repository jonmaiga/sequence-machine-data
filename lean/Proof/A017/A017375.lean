import Prog.A017.A0173

/-- A017375: a(n) = (10*n + 8)^11. -/
theorem A017375.anchor (n : ℕ) :
    A017375 n = (10 * (n : ℤ) + 8) ^ 11 := by
  try unfold A017375
  try unfold A017375.P7827636657405793325.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
