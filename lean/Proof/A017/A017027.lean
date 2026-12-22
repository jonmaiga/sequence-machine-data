import Prog.A017.A0170

/-- A017027: a(n) = (7*n + 3)^11. -/
theorem A017027.anchor (n : ℕ) :
    A017027 n = (7 * (n : ℤ) + 3) ^ 11 := by
  try unfold A017027
  try unfold A017027.P8932475344409252777.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
