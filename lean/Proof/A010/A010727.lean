import Prog.A010.A0107

/-- A010727: Constant sequence: the all 7's sequence. -/
theorem A010727.anchor (n : ℕ) :
    A010727 n = 7 := by
  try unfold A010727
  try unfold A010727.P9096953878082945107.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
