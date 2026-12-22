import Prog.A010.A0108

/-- A010864: Constant sequence: a(n) = 25. -/
theorem A010864.anchor (n : ℕ) :
    A010864 n = 25 := by
  try unfold A010864
  try unfold A010864.P12608310712065961452.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
