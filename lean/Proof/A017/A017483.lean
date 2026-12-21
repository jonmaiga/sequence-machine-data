import Prog.A017.A0174

/-- A017483: a(n) = (11*n + 7)^11. -/
theorem A017483.anchor (n : ℕ) :
    A017483 n = (11 * (n : ℤ) + 7) ^ 11 := by
  try unfold A017483
  try unfold A017483.P12503272828368567968.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
