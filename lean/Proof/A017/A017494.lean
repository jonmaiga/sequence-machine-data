import Prog.A017.A0174

/-- A017494: a(n) = (11*n + 8)^10. -/
theorem A017494.anchor (n : ℕ) :
    A017494 n = (11 * (n : ℤ) + 8) ^ 10 := by
  try unfold A017494
  try unfold A017494.P14858094841119099856.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
