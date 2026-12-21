import Prog.A010.A0107

/-- A010731: Constant sequence: the all 8's sequence. -/
theorem A010731.anchor (n : ℕ) :
    A010731 n = 8 := by
  try unfold A010731
  try unfold A010731.P8588055963582201784.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
