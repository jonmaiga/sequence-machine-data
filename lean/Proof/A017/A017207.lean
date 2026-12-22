import Prog.A017.A0172

/-- A017207: a(n) = (9*n + 3)^11. -/
theorem A017207.anchor (n : ℕ) :
    A017207 n = (9 * (n : ℤ) + 3) ^ 11 := by
  try unfold A017207
  try unfold A017207.P17836082570226576242.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
