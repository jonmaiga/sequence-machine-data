import Prog.A017.A0172

/-- A017208: a(n) = (9*n + 3)^12. -/
theorem A017208.anchor (n : ℕ) :
    A017208 n = (9 * (n : ℤ) + 3) ^ 12 := by
  try unfold A017208
  try unfold A017208.P14023769473726514491.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
