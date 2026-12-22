import Prog.A010.A0107

/-- A010722: Constant sequence: the all 6's sequence. -/
theorem A010722.anchor (n : ℕ) :
    A010722 n = 6 := by
  try unfold A010722
  try unfold A010722.P9669624315457093523.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
