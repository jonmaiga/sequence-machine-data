import Prog.A010.A0108

/-- A010861: Constant sequence: a(n) = 22. -/
theorem A010861.anchor (n : ℕ) :
    A010861 n = 22 := by
  try unfold A010861
  try unfold A010861.P15324820128231990851.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
