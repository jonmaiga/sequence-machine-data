import Prog.A017.A0171

/-- A017172: a(n) = (9*n)^12. -/
theorem A017172.anchor (n : ℕ) :
    A017172 n = (9 * (n : ℤ)) ^ 12 := by
  try unfold A017172
  try unfold A017172.P303601411145386696.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
