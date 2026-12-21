import Prog.A017.A0174

/-- A017436: a(n) = (11*n + 3)^12. -/
theorem A017436.anchor (n : ℕ) :
    A017436 n = (11 * (n : ℤ) + 3) ^ 12 := by
  try unfold A017436
  try unfold A017436.P8486309297516470622.a
  try unfold A017430
  try unfold A017430.P6567619192077289923.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
