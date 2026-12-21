import Prog.A017.A0176

/-- A017628: a(n) = (12*n + 8)^12. -/
theorem A017628.anchor (n : ℕ) :
    A017628 n = (12 * (n : ℤ) + 8) ^ 12 := by
  try unfold A017628
  try unfold A017628.P15145105878644381816.a
  try unfold A017620
  try unfold A017620.P4519593927974684346.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
