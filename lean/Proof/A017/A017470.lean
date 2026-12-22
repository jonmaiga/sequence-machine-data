import Prog.A017.A0174

/-- A017470: a(n) = (11*n + 6)^10. -/
theorem A017470.anchor (n : ℕ) :
    A017470 n = (11 * (n : ℤ) + 6) ^ 10 := by
  try unfold A017470
  try unfold A017470.P9379672990976218614.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
