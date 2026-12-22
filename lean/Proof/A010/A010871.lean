import Prog.A010.A0108

/-- A010871: Constant sequence: a(n) = 32. -/
theorem A010871.anchor (n : ℕ) :
    A010871 n = 32 := by
  try unfold A010871
  try unfold A010871.P18382733028465623829.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
