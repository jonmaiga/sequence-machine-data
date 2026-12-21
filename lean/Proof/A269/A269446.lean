import Prog.A269.A2694

/-- A269446: a(n) = n*(n^6 + n^3 + 1)*(n^6 - n^3 + 1)*(n^2 + n + 1)*(n^2 - n + 1)*(n + 1) + 1. -/
theorem A269446.anchor (n : ℕ) :
    A269446 n = (n : ℤ) * ((n : ℤ) ^ 6 + (n : ℤ) ^ 3 + 1) * ((n : ℤ) ^ 6 - (n : ℤ) ^ 3 + 1) * ((n : ℤ) ^ 2 + (n : ℤ) + 1) * ((n : ℤ) ^ 2 - (n : ℤ) + 1) * ((n : ℤ) + 1) + 1 := by
  try unfold A269446
  try unfold A269446.P368293158704612363.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
