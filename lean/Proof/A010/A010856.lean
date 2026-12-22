import Prog.A010.A0108

/-- A010856: Constant sequence: a(n) = 17. -/
theorem A010856.anchor (n : ℕ) :
    A010856 n = 17 := by
  try unfold A010856
  try unfold A010856.P726888886131703003.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
