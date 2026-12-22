import Prog.A017.A0171

/-- A017100: a(n) = (8*n + 2)^12. -/
theorem A017100.anchor (n : ℕ) :
    A017100 n = (8 * (n : ℤ) + 2) ^ 12 := by
  try unfold A017100
  try unfold A017100.P4151558504561270218.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
