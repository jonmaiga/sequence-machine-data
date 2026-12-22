import Prog.A017.A0175

/-- A017519: a(n) = (11*n + 10)^11. -/
theorem A017519.anchor (n : ℕ) :
    A017519 n = (11 * (n : ℤ) + 10) ^ 11 := by
  try unfold A017519
  try unfold A017519.P17262710236021594759.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
