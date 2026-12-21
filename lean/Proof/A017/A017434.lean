import Prog.A017.A0174

/-- A017434: a(n) = (11*n + 3)^10. -/
theorem A017434.anchor (n : ℕ) :
    A017434 n = (11 * (n : ℤ) + 3) ^ 10 := by
  try unfold A017434
  try unfold A017434.P13419347983693995977.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
