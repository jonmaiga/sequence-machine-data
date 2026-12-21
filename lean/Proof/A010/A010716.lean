import Prog.A010.A0107

/-- A010716: Constant sequence: the all 5's sequence. -/
theorem A010716.anchor (n : ℕ) :
    A010716 n = 5 := by
  try unfold A010716
  try unfold A010716.P9652254536157814019.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
