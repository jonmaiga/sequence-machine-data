import Prog.A157.A1578

/-- A157853: a(n) = 3600*n^2 - 1601*n + 178. -/
theorem A157853.anchor (n : ℕ) :
    A157853 (n + 1) = 3600 * (n + 1 : ℤ) ^ 2 - 1601 * (n + 1 : ℤ) + 178 := by
  try unfold A157853
  try unfold A157853.P5714258803807178798.a
  try unfold A017245
  try unfold A017245.P13986592314876826789.a
  try unfold A157265
  try unfold A157265.P9165229674493035226.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals try simp (disch := omega) only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.cast_sub,
    Int.toNat_of_nonneg, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
