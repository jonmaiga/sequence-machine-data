import Prog.A017.A0174

/-- A017424: a(n) = (11*n + 2)^12. -/
theorem A017424.anchor (n : ℕ) :
    A017424 n = (11 * (n : ℤ) + 2) ^ 12 := by
  try unfold A017424
  try unfold A017424.P5706487412461211673.a
  try unfold A017418
  try unfold A017418.P1042390322104948958.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
