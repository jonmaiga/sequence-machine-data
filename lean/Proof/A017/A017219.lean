import Prog.A017.A0172

/-- A017219: a(n) = (9*n + 4)^11. -/
theorem A017219.anchor (n : ℕ) :
    A017219 n = (9 * (n : ℤ) + 4) ^ 11 := by
  try unfold A017219
  try unfold A017219.P9163694486337769411.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
