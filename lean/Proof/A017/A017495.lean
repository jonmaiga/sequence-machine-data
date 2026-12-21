import Prog.A017.A0174

/-- A017495: a(n) = (11*n + 8)^11. -/
theorem A017495.anchor (n : ℕ) :
    A017495 n = (11 * (n : ℤ) + 8) ^ 11 := by
  try unfold A017495
  try unfold A017495.P12740080959076139979.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
