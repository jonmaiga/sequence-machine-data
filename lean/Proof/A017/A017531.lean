import Prog.A017.A0175

/-- A017531: a(n) = (12*n)^11. -/
theorem A017531.anchor (n : ℕ) :
    A017531 n = (12 * (n : ℤ)) ^ 11 := by
  try unfold A017531
  try unfold A017531.P9594972403432298385.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
