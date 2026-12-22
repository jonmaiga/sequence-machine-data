import Prog.A157.A1572

/-- A157267: a(n) = 10368*n^2 - 4896*n + 577. -/
theorem A157267.anchor (n : ℕ) :
    A157267 (n + 1) = 10368 * (n + 1 : ℤ) ^ 2 - 4896 * (n + 1 : ℤ) + 577 := by
  try unfold A157267
  try unfold A157267.P12656285102130768072.a
  try unfold A154515
  try unfold A154515.P13234221948631977921.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals try simp (disch := omega) only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.cast_sub,
    Int.toNat_of_nonneg, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
