import Prog.A017.A0171

/-- A017136: a(n) = (8*n + 5)^12. -/
theorem A017136.anchor (n : ℕ) :
    A017136 n = (8 * (n : ℤ) + 5) ^ 12 := by
  try unfold A017136
  try unfold A017136.P2836429619687993290.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
