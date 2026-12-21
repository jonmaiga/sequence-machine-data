import Prog.A157.A1576

/-- A157613: a(n) = 2662*n + 22. -/
theorem A157613.anchor (n : ℕ) :
    A157613 (n + 1) = 2662 * (n + 1 : ℤ) + 22 := by
  try unfold A157613
  try unfold A157613.P2609012577081051597.a
  try unfold A157958
  try unfold A157958.P10452381409287298142.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals try simp (disch := omega) only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.cast_sub,
    Int.toNat_of_nonneg, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
