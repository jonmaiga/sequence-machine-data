import Prog.A017.A0176

/-- A017662: a(n) = (12*n + 11)^10. -/
theorem A017662.anchor (n : ℕ) :
    A017662 n = (12 * (n : ℤ) + 11) ^ 10 := by
  try unfold A017662
  try unfold A017662.P2987800144199266660.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
