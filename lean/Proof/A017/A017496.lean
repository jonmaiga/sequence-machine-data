import Prog.A017.A0174

/-- A017496: a(n) = (11*n + 8)^12. -/
theorem A017496.anchor (n : ℕ) :
    A017496 n = (11 * (n : ℤ) + 8) ^ 12 := by
  try unfold A017496
  try unfold A017496.P7123012820231131758.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
