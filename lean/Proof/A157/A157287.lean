import Prog.A157.A1572

/-- A157287: a(n) = 1728*n - 24. -/
theorem A157287.anchor (n : ℕ) :
    A157287 (n + 1) = 1728 * (n + 1 : ℤ) - 24 := by
  try unfold A157287
  try unfold A157287.P2654609442783675831.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
