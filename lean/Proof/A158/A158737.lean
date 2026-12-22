import Prog.A158.A1587

/-- A158737: a(n) = 1296*n^2 - 36. -/
theorem A158737.anchor (n : ℕ) :
    A158737 (n + 1) = 1296 * (n + 1 : ℤ) ^ 2 - 36 := by
  try unfold A158737
  try unfold A158737.P17281014902818735769.a
  try unfold A136017
  try unfold A136017.P15592961706062905529.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals try simp (disch := omega) only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.cast_sub,
    Int.toNat_of_nonneg, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
