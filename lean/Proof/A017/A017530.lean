import Prog.A017.A0175

/-- A017530: a(n) = (12*n)^10. -/
theorem A017530.anchor (n : ℕ) :
    A017530 n = (12 * (n : ℤ)) ^ 10 := by
  try unfold A017530
  try unfold A017530.P4551179437338694486.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
