import Prog.A157.A1578

/-- A157863: a(n) = 103680000*n^2 + 28800*n + 1. -/
theorem A157863.anchor (n : ℕ) :
    A157863 (n + 1) = 103680000 * (n + 1 : ℤ) ^ 2 + 28800 * (n + 1 : ℤ) + 1 := by
  try unfold A157863
  try unfold A157863.P15523620367510719815.a
  try unfold A157664
  try unfold A157664.P2362905874633830235.a
  try unfold A157956
  try unfold A157956.P2998159344433925523.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals try simp (disch := omega) only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.cast_sub,
    Int.toNat_of_nonneg, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
