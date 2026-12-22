import Prog.A017.A0175

/-- A017579: a(n) = (12*n + 4)^11. -/
theorem A017579.anchor (n : ℕ) :
    A017579 n = (12 * (n : ℤ) + 4) ^ 11 := by
  try unfold A017579
  try unfold A017579.P9533638682460359876.a
  try unfold A017569
  try unfold A017569.P14340039372117997380.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
