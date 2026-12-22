import Prog.A154.A1543

/-- A154374: a(n) = 1250*n^2 - 100*n + 1. -/
theorem A154374.anchor (n : ℕ) :
    A154374 (n + 1) = 1250 * (n + 1 : ℤ) ^ 2 - 100 * (n + 1 : ℤ) + 1 := by
  try unfold A154374
  try unfold A154374.P15307449778477284844.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
