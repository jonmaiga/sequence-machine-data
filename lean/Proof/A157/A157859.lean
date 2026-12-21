import Prog.A157.A1578

/-- A157859: a(n) = 103680000*n^2 - 28800*n + 1. -/
theorem A157859.anchor (n : ℕ) :
    A157859 (n + 1) = 103680000 * (n + 1 : ℤ) ^ 2 - 28800 * (n + 1 : ℤ) + 1 := by
  try unfold A157859
  try unfold A157859.P9820114646623082930.a
  try unfold A157661
  try unfold A157661.P7300076957071108765.a
  try unfold A157955
  try unfold A157955.P12703830212942788044.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals try simp (disch := omega) only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.cast_sub,
    Int.toNat_of_nonneg, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
