import Prog.A017.A0172

/-- A017243: a(n) = (9*n + 6)^11. -/
theorem A017243.anchor (n : ℕ) :
    A017243 n = (9 * (n : ℤ) + 6) ^ 11 := by
  try unfold A017243
  try unfold A017243.P13440315984935115234.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
