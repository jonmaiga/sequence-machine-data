import Prog.A157.A1576

/-- A157614: a(n) = 29282*n^2 + 484*n + 1. -/
theorem A157614.anchor (n : ℕ) :
    A157614 (n + 1) = 29282 * (n + 1 : ℤ) ^ 2 + 484 * (n + 1 : ℤ) + 1 := by
  try unfold A157614
  try unfold A157614.P5119007553735552971.a
  try unfold A158131
  try unfold A158131.P7083311342497824103.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals try simp (disch := omega) only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.cast_sub,
    Int.toNat_of_nonneg, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
