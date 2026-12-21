import Prog.A010.A0108

/-- A010857: Constant sequence: a(n) = 18. -/
theorem A010857.anchor (n : ℕ) :
    A010857 n = 18 := by
  try unfold A010857
  try unfold A010857.P17845160359476819011.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
