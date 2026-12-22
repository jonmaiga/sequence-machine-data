import Prog.A017.A0175

/-- A017566: a(n) = (12*n + 3)^10. -/
theorem A017566.anchor (n : ℕ) :
    A017566 n = (12 * (n : ℤ) + 3) ^ 10 := by
  try unfold A017566
  try unfold A017566.P2276773873941802290.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
