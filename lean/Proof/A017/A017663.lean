import Prog.A017.A0176

/-- A017663: a(n) = (12*n + 11)^11. -/
theorem A017663.anchor (n : ℕ) :
    A017663 n = (12 * (n : ℤ) + 11) ^ 11 := by
  try unfold A017663
  try unfold A017663.P2199701925322886085.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
