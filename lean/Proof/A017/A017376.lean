import Prog.A017.A0173

/-- A017376: a(n) = (10*n + 8)^12. -/
theorem A017376.anchor (n : ℕ) :
    A017376 n = (10 * (n : ℤ) + 8) ^ 12 := by
  try unfold A017376
  try unfold A017376.P4023749501450917151.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
