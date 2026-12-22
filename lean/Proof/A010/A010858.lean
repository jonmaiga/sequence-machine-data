import Prog.A010.A0108

/-- A010858: Constant sequence: a(n) = 19. -/
theorem A010858.anchor (n : ℕ) :
    A010858 n = 19 := by
  try unfold A010858
  try unfold A010858.P10017582273979282909.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
