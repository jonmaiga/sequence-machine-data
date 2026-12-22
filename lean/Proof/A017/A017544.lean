import Prog.A017.A0175

/-- A017544: a(n) = (12*n + 1)^12. -/
theorem A017544.anchor (n : ℕ) :
    A017544 n = (12 * (n : ℤ) + 1) ^ 12 := by
  try unfold A017544
  try unfold A017544.P5234558215011940767.a
  try unfold A017538
  try unfold A017538.P16257653880807579146.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
