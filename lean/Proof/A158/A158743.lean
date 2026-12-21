import Prog.A158.A1587

/-- A158743: a(n) = 1369*n^2 - 37. -/
theorem A158743.anchor (n : ℕ) :
    A158743 (n + 1) = 1369 * (n + 1 : ℤ) ^ 2 - 37 := by
  try unfold A158743
  try unfold A158743.P11160316615445765293.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
