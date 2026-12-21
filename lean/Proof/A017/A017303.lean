import Prog.A017.A0173

/-- A017303: a(n) = (10*n + 2)^11. -/
theorem A017303.anchor (n : ℕ) :
    A017303 n = (10 * (n : ℤ) + 2) ^ 11 := by
  try unfold A017303
  try unfold A017303.P8592015519256419117.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
