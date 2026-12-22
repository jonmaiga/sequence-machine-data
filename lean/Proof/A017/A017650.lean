import Prog.A017.A0176

/-- A017650: a(n) = (12*n + 10)^10. -/
theorem A017650.anchor (n : ℕ) :
    A017650 n = (12 * (n : ℤ) + 10) ^ 10 := by
  try unfold A017650
  try unfold A017650.P9065276050790187815.a
  try unfold A017645
  try unfold A017645.P2908215339894729574.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
