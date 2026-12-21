import Prog.A017.A0171

/-- A017171: a(n) = (9*n)^11. -/
theorem A017171.anchor (n : ℕ) :
    A017171 n = (9 * (n : ℤ)) ^ 11 := by
  try unfold A017171
  try unfold A017171.P10275361647005364010.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
