import Prog.A156.A1568

/-- A156868: a(n) = 729000*n + 180. -/
theorem A156868.anchor (n : ℕ) :
    A156868 (n + 1) = 729000 * (n + 1 : ℤ) + 180 := by
  try unfold A156868
  try unfold A156868.P10926820018106641878.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
