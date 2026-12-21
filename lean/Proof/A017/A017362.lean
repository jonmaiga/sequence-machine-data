import Prog.A017.A0173

/-- A017362: a(n) = (10*n + 7)^10. -/
theorem A017362.anchor (n : ℕ) :
    A017362 n = (10 * (n : ℤ) + 7) ^ 10 := by
  try unfold A017362
  try unfold A017362.P2714099882891412794.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
