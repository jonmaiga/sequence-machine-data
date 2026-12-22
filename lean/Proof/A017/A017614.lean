import Prog.A017.A0176

/-- A017614: a(n) = (12*n + 7)^10. -/
theorem A017614.anchor (n : ℕ) :
    A017614 n = (12 * (n : ℤ) + 7) ^ 10 := by
  try unfold A017614
  try unfold A017614.P17440263388058444093.a
  try unfold A017609
  try unfold A017609.P16179523654443317798.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
