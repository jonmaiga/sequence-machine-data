import Prog.A158.A1587

/-- A158775: a(n) = 1600*n^2 + 40. -/
theorem A158775.anchor (n : ℕ) :
    A158775 (n + 1) = 1600 * (n + 1 : ℤ) ^ 2 + 40 := by
  try unfold A158775
  try unfold A158775.P6408366669123313915.a
  try unfold A158602
  try unfold A158602.P7268378752972568757.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
