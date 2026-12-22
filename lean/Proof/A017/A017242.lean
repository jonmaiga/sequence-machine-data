import Prog.A017.A0172

/-- A017242: a(n) = (9*n + 6)^10. -/
theorem A017242.anchor (n : ℕ) :
    A017242 n = (9 * (n : ℤ) + 6) ^ 10 := by
  try unfold A017242
  try unfold A017242.P1090873834540150701.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
