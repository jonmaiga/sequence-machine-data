import Prog.A017.A0171

/-- A017159: a(n) = (8*n + 7)^11. -/
theorem A017159.anchor (n : ℕ) :
    A017159 n = (8 * (n : ℤ) + 7) ^ 11 := by
  try unfold A017159
  try unfold A017159.P4335888309688400801.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
