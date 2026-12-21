import Prog.A017.A0174

/-- A017446: a(n) = (11*n + 4)^10. -/
theorem A017446.anchor (n : ℕ) :
    A017446 n = (11 * (n : ℤ) + 4) ^ 10 := by
  try unfold A017446
  try unfold A017446.P10822312935656090762.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
