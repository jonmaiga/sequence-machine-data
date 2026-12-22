import Prog.A017.A0172

/-- A017266: a(n) = (9*n + 8)^10. -/
theorem A017266.anchor (n : ℕ) :
    A017266 n = (9 * (n : ℤ) + 8) ^ 10 := by
  try unfold A017266
  try unfold A017266.P13739532168217078291.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
