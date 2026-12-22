import Prog.A017.A0173

/-- A017316: a(n) = (10*n + 3)^12. -/
theorem A017316.anchor (n : ℕ) :
    A017316 n = (10 * (n : ℤ) + 3) ^ 12 := by
  try unfold A017316
  try unfold A017316.P15902734492766838353.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
