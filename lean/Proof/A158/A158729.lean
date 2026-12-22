import Prog.A158.A1587

/-- A158729: a(n) = 1156*n^2 - 34. -/
theorem A158729.anchor (n : ℕ) :
    A158729 (n + 1) = 1156 * (n + 1 : ℤ) ^ 2 - 34 := by
  try unfold A158729
  try unfold A158729.P13009135757130666035.a
  try unfold A158588
  try unfold A158588.P7989450247486132535.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals try simp (disch := omega) only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.cast_sub,
    Int.toNat_of_nonneg, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
