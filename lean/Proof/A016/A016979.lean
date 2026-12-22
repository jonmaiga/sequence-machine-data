import Prog.A016.A0169

/-- A016979: a(n) = (6*n + 5)^11. -/
theorem A016979.anchor (n : ℕ) :
    A016979 n = (6 * (n : ℤ) + 5) ^ 11 := by
  try unfold A016979
  try unfold A016979.P4167996162715611553.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
