import Prog.A017.A0176

/-- A017615: a(n) = (12*n + 7)^11. -/
theorem A017615.anchor (n : ℕ) :
    A017615 n = (12 * (n : ℤ) + 7) ^ 11 := by
  try unfold A017615
  try unfold A017615.P10115782814058823289.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
