import Prog.A017.A0172

/-- A017290: a(n) = (10*n + 1)^10. -/
theorem A017290.anchor (n : ℕ) :
    A017290 n = (10 * (n : ℤ) + 1) ^ 10 := by
  try unfold A017290
  try unfold A017290.P9294275726391205657.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
