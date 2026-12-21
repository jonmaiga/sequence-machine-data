import Prog.A158.A1587

/-- A158773: a(n) = 1600*n^2 - 40. -/
theorem A158773.anchor (n : ℕ) :
    A158773 (n + 1) = 1600 * (n + 1 : ℤ) ^ 2 - 40 := by
  try unfold A158773
  try unfold A158773.P9913520330111839781.a
  try unfold A158598
  try unfold A158598.P262584789850618516.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals try simp (disch := omega) only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.cast_sub,
    Int.toNat_of_nonneg, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
