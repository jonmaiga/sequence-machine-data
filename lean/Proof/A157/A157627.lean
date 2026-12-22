import Prog.A157.A1576

/-- A157627: a(n) = 8000n - 6040. -/
theorem A157627.anchor (n : ℕ) :
    A157627 (n + 1) = 8000 * (n + 1 : ℤ) - 6040 := by
  try unfold A157627
  try unfold A157627.P13299627642857711962.a
  try unfold A016813
  try unfold A016813.P15626904835145642280.a
  try unfold A157515
  try unfold A157515.P11988214795206402977.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals try simp (disch := omega) only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.cast_sub,
    Int.toNat_of_nonneg, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
