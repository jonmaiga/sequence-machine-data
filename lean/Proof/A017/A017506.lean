import Prog.A017.A0175

/-- A017506: a(n) = (11*n + 9)^10. -/
theorem A017506.anchor (n : ℕ) :
    A017506 n = (11 * (n : ℤ) + 9) ^ 10 := by
  try unfold A017506
  try unfold A017506.P2119078812924604675.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
