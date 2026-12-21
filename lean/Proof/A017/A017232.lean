import Prog.A017.A0172

/-- A017232: a(n) = (9*n + 5)^12. -/
theorem A017232.anchor (n : ℕ) :
    A017232 n = (9 * (n : ℤ) + 5) ^ 12 := by
  try unfold A017232
  try unfold A017232.P337163691469319655.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
