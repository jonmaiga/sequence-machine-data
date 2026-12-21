import Prog.A017.A0176

/-- A017652: a(n) = (12*n + 10)^12. -/
theorem A017652.anchor (n : ℕ) :
    A017652 n = (12 * (n : ℤ) + 10) ^ 12 := by
  try unfold A017652
  try unfold A017652.P5119198925447206356.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
