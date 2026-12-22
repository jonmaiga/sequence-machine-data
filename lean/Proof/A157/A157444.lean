import Prog.A157.A1574

/-- A157444: a(n) = 1331*n - 209. -/
theorem A157444.anchor (n : ℕ) :
    A157444 (n + 1) = 1331 * (n + 1 : ℤ) - 209 := by
  try unfold A157444
  try unfold A157444.P3765960402501703196.a
  try unfold A158130
  try unfold A158130.P15621035192484013902.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals try simp (disch := omega) only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.cast_sub,
    Int.toNat_of_nonneg, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
