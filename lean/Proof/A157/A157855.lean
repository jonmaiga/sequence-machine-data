import Prog.A157.A1578

/-- A157855: a(n) = 103680000*n^2 - 46108800*n + 5126401. -/
theorem A157855.anchor (n : ℕ) :
    A157855 (n + 1) = 103680000 * (n + 1 : ℤ) ^ 2 - 46108800 * (n + 1 : ℤ) + 5126401 := by
  try unfold A157855
  try unfold A157855.P8984968890830206206.a
  try unfold A017245
  try unfold A017245.P13986592314876826789.a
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
