import Prog.A017.A0172

/-- A017268: a(n) = (9*n + 8)^12. -/
theorem A017268.anchor (n : ℕ) :
    A017268 n = (9 * (n : ℤ) + 8) ^ 12 := by
  try unfold A017268
  try unfold A017268.P6991969561632431600.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
