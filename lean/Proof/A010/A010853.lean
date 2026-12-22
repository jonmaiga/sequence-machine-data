import Prog.A010.A0108

/-- A010853: Constant sequence: a(n) = 14. -/
theorem A010853.anchor (n : ℕ) :
    A010853 n = 14 := by
  try unfold A010853
  try unfold A010853.P5553455663036499068.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
