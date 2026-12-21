import Prog.A017.A0175

/-- A017592: a(n) = (12*n + 5)^12. -/
theorem A017592.anchor (n : ℕ) :
    A017592 n = (12 * (n : ℤ) + 5) ^ 12 := by
  try unfold A017592
  try unfold A017592.P3144249784874374152.a
  try unfold A017586
  try unfold A017586.P7448404478609709150.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
