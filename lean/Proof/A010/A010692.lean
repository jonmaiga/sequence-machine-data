import Prog.A010.A0106

/-- A010692: Constant sequence: a(n) = 10. -/
theorem A010692.anchor (n : ℕ) :
    A010692 n = 10 := by
  try unfold A010692
  try unfold A010692.P5054497695291166357.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
