import Prog.A157.A1574

/-- A157448: a(n) = 2048*n^2 - 128*n + 1. -/
theorem A157448.anchor (n : ℕ) :
    A157448 (n + 1) = 2048 * (n + 1 : ℤ) ^ 2 - 128 * (n + 1 : ℤ) + 1 := by
  try unfold A157448
  try unfold A157448.P10982465410716432833.a
  try unfold A239128
  try unfold A239128.P2502981903512126287.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals try simp (disch := omega) only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.cast_sub,
    Int.toNat_of_nonneg, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
