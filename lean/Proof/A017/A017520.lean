import Prog.A017.A0175

/-- A017520: a(n) = (11*n + 10)^12. -/
theorem A017520.anchor (n : ℕ) :
    A017520 n = (11 * (n : ℤ) + 10) ^ 12 := by
  try unfold A017520
  try unfold A017520.P5605822555976302289.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
