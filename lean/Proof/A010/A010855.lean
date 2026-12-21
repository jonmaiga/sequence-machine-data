import Prog.A010.A0108

/-- A010855: Constant sequence: a(n) = 16. -/
theorem A010855.anchor (n : ℕ) :
    A010855 n = 16 := by
  try unfold A010855
  try unfold A010855.P14891600134398643137.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
