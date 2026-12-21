import Prog.A017.A0175

/-- A017580: a(n) = (12*n + 4)^12. -/
theorem A017580.anchor (n : ℕ) :
    A017580 n = (12 * (n : ℤ) + 4) ^ 12 := by
  try unfold A017580
  try unfold A017580.P4236672665686554214.a
  try unfold A017574
  try unfold A017574.P7333778575249703300.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
