import Prog.A154.A1543

/-- A154375: a(n) = 1250*n^2 + 100*n + 1. -/
theorem A154375.anchor (n : ℕ) :
    A154375 (n + 1) = 1250 * (n + 1 : ℤ) ^ 2 + 100 * (n + 1 : ℤ) + 1 := by
  try unfold A154375
  try unfold A154375.P219219264748606008.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
