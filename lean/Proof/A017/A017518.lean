import Prog.A017.A0175

/-- A017518: a(n) = (11*n + 10)^10. -/
theorem A017518.anchor (n : ℕ) :
    A017518 n = (11 * (n : ℤ) + 10) ^ 10 := by
  try unfold A017518
  try unfold A017518.P18338840761413465051.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
