import Prog.A017.A0171

/-- A017147: a(n) = (8*n+6)^11. -/
theorem A017147.anchor (n : ℕ) :
    A017147 n = (8 * (n : ℤ) + 6) ^ 11 := by
  try unfold A017147
  try unfold A017147.P560574295820234927.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
