import Prog.A017.A0176

/-- A017616: a(n) = (12*n + 7)^12. -/
theorem A017616.anchor (n : ℕ) :
    A017616 n = (12 * (n : ℤ) + 7) ^ 12 := by
  try unfold A017616
  try unfold A017616.P8615855747772831560.a
  try unfold A017608
  try unfold A017608.P18292931235752520521.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
