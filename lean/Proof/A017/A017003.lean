import Prog.A017.A0170

/-- A017003: a(n) = (7*n + 1)^11. -/
theorem A017003.anchor (n : ℕ) :
    A017003 n = (7 * (n : ℤ) + 1) ^ 11 := by
  try unfold A017003
  try unfold A017003.P16323201184450545233.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
