import Prog.A017.A0171

/-- A017196: a(n) = (9*n + 2)^12. -/
theorem A017196.anchor (n : ℕ) :
    A017196 n = (9 * (n : ℤ) + 2) ^ 12 := by
  try unfold A017196
  try unfold A017196.P3432553499816241829.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
