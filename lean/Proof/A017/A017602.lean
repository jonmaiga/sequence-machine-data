import Prog.A017.A0176

/-- A017602: a(n) = (12*n + 6)^10. -/
theorem A017602.anchor (n : ℕ) :
    A017602 n = (12 * (n : ℤ) + 6) ^ 10 := by
  try unfold A017602
  try unfold A017602.P16234421217229870811.a
  try unfold A017602.P16234421217229870811.f1
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
