import Prog.A017.A0175

/-- A017532: a(n) = (12*n)^12. -/
theorem A017532.anchor (n : ℕ) :
    A017532 n = (12 * (n : ℤ)) ^ 12 := by
  try unfold A017532
  try unfold A017532.P15576571293824864821.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
