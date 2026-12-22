import Prog.A010.A0108

/-- A010863: Constant sequence: a(n) = 24. -/
theorem A010863.anchor (n : ℕ) :
    A010863 n = 24 := by
  try unfold A010863
  try unfold A010863.P2282483391725482280.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
