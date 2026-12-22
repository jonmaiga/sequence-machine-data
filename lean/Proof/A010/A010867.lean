import Prog.A010.A0108

/-- A010867: Constant sequence: a(n) = 28. -/
theorem A010867.anchor (n : ℕ) :
    A010867 n = 28 := by
  try unfold A010867
  try unfold A010867.P4075359173864053329.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
