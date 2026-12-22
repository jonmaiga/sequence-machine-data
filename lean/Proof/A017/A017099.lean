import Prog.A017.A0170

/-- A017099: a(n) = (8*n + 2)^11. -/
theorem A017099.anchor (n : ℕ) :
    A017099 n = (8 * (n : ℤ) + 2) ^ 11 := by
  try unfold A017099
  try unfold A017099.P14980138024482231644.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
