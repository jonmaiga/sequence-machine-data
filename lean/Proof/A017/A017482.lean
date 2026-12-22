import Prog.A017.A0174

/-- A017482: a(n) = (11*n + 7)^10. -/
theorem A017482.anchor (n : ℕ) :
    A017482 n = (11 * (n : ℤ) + 7) ^ 10 := by
  try unfold A017482
  try unfold A017482.P614574293969690174.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
