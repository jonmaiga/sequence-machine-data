import Prog.A017.A0171

/-- A017183: a(n) = (9*n + 1)^11. -/
theorem A017183.anchor (n : ℕ) :
    A017183 n = (9 * (n : ℤ) + 1) ^ 11 := by
  try unfold A017183
  try unfold A017183.P13445340779960988229.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
