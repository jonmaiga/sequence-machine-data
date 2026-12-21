import Prog.A017.A0172

/-- A017278: a(n) = (10*n)^10. -/
theorem A017278.anchor (n : ℕ) :
    A017278 n = (10 * (n : ℤ)) ^ 10 := by
  try unfold A017278
  try unfold A017278.P18360808120557876019.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
