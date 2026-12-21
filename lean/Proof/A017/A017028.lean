import Prog.A017.A0170

/-- A017028: a(n) = (7*n + 3)^12. -/
theorem A017028.anchor (n : ℕ) :
    A017028 n = (7 * (n : ℤ) + 3) ^ 12 := by
  try unfold A017028
  try unfold A017028.P4167946875187745514.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
