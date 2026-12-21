import Prog.A010.A0108

/-- A010860: Constant sequence: a(n) = 21. -/
theorem A010860.anchor (n : ℕ) :
    A010860 n = 21 := by
  try unfold A010860
  try unfold A010860.P2291233977842068164.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
