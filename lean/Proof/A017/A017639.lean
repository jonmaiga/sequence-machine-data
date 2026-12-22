import Prog.A017.A0176

/-- A017639: a(n) = (12*n + 9)^11. -/
theorem A017639.anchor (n : ℕ) :
    A017639 n = (12 * (n : ℤ) + 9) ^ 11 := by
  try unfold A017639
  try unfold A017639.P7501189429813619337.a
  try unfold A017629
  try unfold A017629.P13557474233053533782.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
