import Prog.A017.A0174

/-- A017410: a(n) = (11*n + 1)^10. -/
theorem A017410.anchor (n : ℕ) :
    A017410 n = (11 * (n : ℤ) + 1) ^ 10 := by
  try unfold A017410
  try unfold A017410.P8123803700690621047.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
