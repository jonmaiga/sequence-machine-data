import Prog.A017.A0173

/-- A017327: a(n) = (10*n + 4)^11. -/
theorem A017327.anchor (n : ℕ) :
    A017327 n = (10 * (n : ℤ) + 4) ^ 11 := by
  try unfold A017327
  try unfold A017327.P18407365285354385300.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
