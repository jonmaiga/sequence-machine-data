import Prog.A017.A0172

/-- A017256: a(n) = (9*n + 7)^12. -/
theorem A017256.anchor (n : ℕ) :
    A017256 n = (9 * (n : ℤ) + 7) ^ 12 := by
  try unfold A017256
  try unfold A017256.P8056910619959254084.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
