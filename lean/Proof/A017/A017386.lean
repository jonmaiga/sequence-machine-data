import Prog.A017.A0173

/-- A017386: a(n) = (10*n + 9)^10. -/
theorem A017386.anchor (n : ℕ) :
    A017386 n = (10 * (n : ℤ) + 9) ^ 10 := by
  try unfold A017386
  try unfold A017386.P10043999307237885397.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
