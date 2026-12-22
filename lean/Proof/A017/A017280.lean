import Prog.A017.A0172

/-- A017280: a(n) = (10*n)^12. -/
theorem A017280.anchor (n : ℕ) :
    A017280 n = (10 * (n : ℤ)) ^ 12 := by
  try unfold A017280
  try unfold A017280.P14385373554796804177.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
