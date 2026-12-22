import Prog.A017.A0175

/-- A017508: a(n) = (11*n + 9)^12. -/
theorem A017508.anchor (n : ℕ) :
    A017508 n = (11 * (n : ℤ) + 9) ^ 12 := by
  try unfold A017508
  try unfold A017508.P6004458151499002601.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
