import Prog.A017.A0170

/-- A017088: a(n) = (8*n + 1)^12. -/
theorem A017088.anchor (n : ℕ) :
    A017088 n = (8 * (n : ℤ) + 1) ^ 12 := by
  try unfold A017088
  try unfold A017088.P4968326750848588587.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
