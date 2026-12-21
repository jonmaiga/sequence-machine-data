import Prog.A017.A0175

/-- A017542: a(n) = (12*n + 1)^10. -/
theorem A017542.anchor (n : ℕ) :
    A017542 n = (12 * (n : ℤ) + 1) ^ 10 := by
  try unfold A017542
  try unfold A017542.P16254247184578419740.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
