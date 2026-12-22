import Prog.A016.A0169

/-- A016908: a(n) = (5*n + 4)^12. -/
theorem A016908.anchor (n : ℕ) :
    A016908 n = (5 * (n : ℤ) + 4) ^ 12 := by
  try unfold A016908
  try unfold A016908.P15443044180089021765.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
