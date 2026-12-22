import Prog.A017.A0173

/-- A017363: a(n) = (10*n + 7)^11. -/
theorem A017363.anchor (n : ℕ) :
    A017363 n = (10 * (n : ℤ) + 7) ^ 11 := by
  try unfold A017363
  try unfold A017363.P12123197062241025157.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
