import Prog.A017.A0173

/-- A017387: a(n) = (10*n + 9)^11. -/
theorem A017387.anchor (n : ℕ) :
    A017387 n = (10 * (n : ℤ) + 9) ^ 11 := by
  try unfold A017387
  try unfold A017387.P15764916115054842187.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
