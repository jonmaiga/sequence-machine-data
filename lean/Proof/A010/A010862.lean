import Prog.A010.A0108

/-- A010862: Constant sequence: a(n) = 23. -/
theorem A010862.anchor (n : ℕ) :
    A010862 n = 23 := by
  try unfold A010862
  try unfold A010862.P17202967208250737117.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
