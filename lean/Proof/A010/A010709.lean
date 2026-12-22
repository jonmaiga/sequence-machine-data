import Prog.A010.A0107

/-- A010709: Constant sequence: the all 4's sequence. -/
theorem A010709.anchor (n : ℕ) :
    A010709 n = 4 := by
  try unfold A010709
  try unfold A010709.P5702017588507696972.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
