import Prog.A017.A0176

/-- A017664: a(n) = (12*n + 11)^12. -/
theorem A017664.anchor (n : ℕ) :
    A017664 n = (12 * (n : ℤ) + 11) ^ 12 := by
  try unfold A017664
  try unfold A017664.P18326788038339852955.a
  try unfold A017658
  try unfold A017658.P14252425101977125742.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
