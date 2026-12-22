import Prog.A017.A0175

/-- A017554: a(n) = (12*n + 2)^10. -/
theorem A017554.anchor (n : ℕ) :
    A017554 n = (12 * (n : ℤ) + 2) ^ 10 := by
  try unfold A017554
  try unfold A017554.P12838832830848015933.a
  try unfold A017549
  try unfold A017549.P9226642879070126315.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
