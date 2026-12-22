import Prog.A010.A0108

/-- A010865: Constant sequence: a(n) = 26. -/
theorem A010865.anchor (n : ℕ) :
    A010865 n = 26 := by
  try unfold A010865
  try unfold A010865.P6163598212782547281.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
