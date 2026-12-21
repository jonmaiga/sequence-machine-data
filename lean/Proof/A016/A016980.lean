import Prog.A016.A0169

/-- A016980: a(n) = (6*n + 5)^12. -/
theorem A016980.anchor (n : ℕ) :
    A016980 n = (6 * (n : ℤ) + 5) ^ 12 := by
  try unfold A016980
  try unfold A016980.P13235911878194339662.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
