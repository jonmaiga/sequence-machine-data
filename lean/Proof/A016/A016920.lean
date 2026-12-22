import Prog.A016.A0169

/-- A016920: a(n) = (6*n)^12. -/
theorem A016920.anchor (n : ℕ) :
    A016920 n = (6 * (n : ℤ)) ^ 12 := by
  try unfold A016920
  try unfold A016920.P1735760101731075758.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
