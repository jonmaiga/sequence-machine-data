import Prog.A157.A1572

/-- A157264: a(n) = 10368*n^2 - 15840*n + 6049. -/
theorem A157264.anchor (n : ℕ) :
    A157264 (n + 1) = 10368 * (n + 1 : ℤ) ^ 2 - 15840 * (n + 1 : ℤ) + 6049 := by
  try unfold A157264
  try unfold A157264.P14008028937066382421.a
  try unfold A154514
  try unfold A154514.P4536566946415829167.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals try simp (disch := omega) only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.cast_sub,
    Int.toNat_of_nonneg, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
