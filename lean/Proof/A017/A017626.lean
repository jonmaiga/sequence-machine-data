import Prog.A017.A0176

/-- A017626: a(n) = (12*n + 8)^10. -/
theorem A017626.anchor (n : ℕ) :
    A017626 n = (12 * (n : ℤ) + 8) ^ 10 := by
  try unfold A017626
  try unfold A017626.P12646747719603163323.a
  try unfold A017621
  try unfold A017621.P6697549991250319689.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
