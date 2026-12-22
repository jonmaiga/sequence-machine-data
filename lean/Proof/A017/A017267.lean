import Prog.A017.A0172

/-- A017267: a(n) = (9*n + 8)^11. -/
theorem A017267.anchor (n : ℕ) :
    A017267 n = (9 * (n : ℤ) + 8) ^ 11 := by
  try unfold A017267
  try unfold A017267.P4601735954259194247.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
