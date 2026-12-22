import Prog.A154.A1543

/-- A154359: a(n) = 1250*n^2 - 700*n + 99. -/
theorem A154359.anchor (n : ℕ) :
    A154359 n = 1250 * (n : ℤ) ^ 2 - 700 * (n : ℤ) + 99 := by
  try unfold A154359
  try unfold A154359.P8856775665768468533.a
  try unfold A154357
  try unfold A154357.P13136961203844613279.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
