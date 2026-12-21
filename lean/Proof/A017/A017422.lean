import Prog.A017.A0174

/-- A017422: a(n) = (11*n + 2)^10. -/
theorem A017422.anchor (n : ℕ) :
    A017422 n = (11 * (n : ℤ) + 2) ^ 10 := by
  try unfold A017422
  try unfold A017422.P10071493767095225458.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
