import Prog.A157.A1578

/-- A157862: a(n) = 1728000*n + 240. -/
theorem A157862.anchor (n : ℕ) :
    A157862 (n + 1) = 1728000 * (n + 1 : ℤ) + 240 := by
  try unfold A157862
  try unfold A157862.P11086760066188653856.a
  try unfold A044102
  try unfold A044102.P13317920450440868156.a
  try unfold A157663
  try unfold A157663.P10223439483150564571.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals try simp (disch := omega) only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.cast_sub,
    Int.toNat_of_nonneg, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
