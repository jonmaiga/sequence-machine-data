import Prog.A010.A0108

/-- A010868: Constant sequence: a(n) = 29. -/
theorem A010868.anchor (n : ℕ) :
    A010868 n = 29 := by
  try unfold A010868
  try unfold A010868.P3656923100899415511.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
