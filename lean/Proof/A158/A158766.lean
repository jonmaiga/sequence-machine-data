import Prog.A158.A1587

/-- A158766: a(n) = 1444*n^2 + 38. -/
theorem A158766.anchor (n : ℕ) :
    A158766 n = 1444 * (n : ℤ) ^ 2 + 38 := by
  try unfold A158766
  try unfold A158766.P1760928194827730081.a
  try unfold A158593
  try unfold A158593.P8745817777594179414.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
