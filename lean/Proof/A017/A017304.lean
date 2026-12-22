import Prog.A017.A0173

/-- A017304: a(n) = (10*n + 2)^12. -/
theorem A017304.anchor (n : ℕ) :
    A017304 n = (10 * (n : ℤ) + 2) ^ 12 := by
  try unfold A017304
  try unfold A017304.P18415540906574917366.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
