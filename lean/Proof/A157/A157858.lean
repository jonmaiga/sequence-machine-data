import Prog.A157.A1578

/-- A157858: a(n) = 1728000*n - 240. -/
theorem A157858.anchor (n : ℕ) :
    A157858 (n + 1) = 1728000 * (n + 1 : ℤ) - 240 := by
  try unfold A157858
  try unfold A157858.P9428969928922990493.a
  try unfold A157858.P9428969928922990493.f1
  try unfold A017113
  try unfold A017113.P3624354701485579327.a
  try unfold A158408
  try unfold A158408.P1165734044989847170.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals try simp (disch := omega) only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.cast_sub,
    Int.toNat_of_nonneg, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
