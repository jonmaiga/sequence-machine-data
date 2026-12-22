import Prog.A157.A1574

/-- A157445: a(n) = 14641*n^2 - 4598*n + 362. -/
theorem A157445.anchor (n : ℕ) :
    A157445 (n + 1) = 14641 * (n + 1 : ℤ) ^ 2 - 4598 * (n + 1 : ℤ) + 362 := by
  try unfold A157445
  try unfold A157445.P4640667069781430741.a
  try unfold A158130
  try unfold A158130.P15621035192484013902.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals try simp (disch := omega) only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.cast_sub,
    Int.toNat_of_nonneg, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
