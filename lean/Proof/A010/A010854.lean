import Prog.A010.A0108

/-- A010854: Constant sequence: a(n) = 15. -/
theorem A010854.anchor (n : ℕ) :
    A010854 n = 15 := by
  try unfold A010854
  try unfold A010854.P10489593981035625203.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
