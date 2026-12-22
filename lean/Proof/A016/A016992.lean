import Prog.A016.A0169

/-- A016992: a(n) = (7*n)^12. -/
theorem A016992.anchor (n : ℕ) :
    A016992 n = (7 * (n : ℤ)) ^ 12 := by
  try unfold A016992
  try unfold A016992.P2473848851357405356.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
