import Prog.A017.A0171

/-- A017124: a(n) = (8*n + 4)^12. -/
theorem A017124.anchor (n : ℕ) :
    A017124 n = (8 * (n : ℤ) + 4) ^ 12 := by
  try unfold A017124
  try unfold A017124.P10760545750830631432.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
