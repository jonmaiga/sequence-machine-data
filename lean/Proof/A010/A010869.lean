import Prog.A010.A0108

/-- A010869: Constant sequence: a(n) = 30. -/
theorem A010869.anchor (n : ℕ) :
    A010869 n = 30 := by
  try unfold A010869
  try unfold A010869.P6470514731029824931.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
