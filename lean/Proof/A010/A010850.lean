import Prog.A010.A0108

/-- A010850: Constant sequence: a(n) = 11. -/
theorem A010850.anchor (n : ℕ) :
    A010850 n = 11 := by
  try unfold A010850
  try unfold A010850.P7590781142339011127.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
