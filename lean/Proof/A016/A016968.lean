import Prog.A016.A0169

/-- A016968: a(n) = (6*n + 4)^12. -/
theorem A016968.anchor (n : ℕ) :
    A016968 n = (6 * (n : ℤ) + 4) ^ 12 := by
  try unfold A016968
  try unfold A016968.P11017691736067139834.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
