import Prog.A010.A0108

/-- A010866: Constant sequence: a(n) = 27. -/
theorem A010866.anchor (n : ℕ) :
    A010866 n = 27 := by
  try unfold A010866
  try unfold A010866.P16168181902353736938.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
