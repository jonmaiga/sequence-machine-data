import Prog.A158.A1586

/-- A158692: a(n) = 1089*n^2 - 33. -/
theorem A158692.anchor (n : ℕ) :
    A158692 (n + 1) = 1089 * (n + 1 : ℤ) ^ 2 - 33 := by
  try unfold A158692
  try unfold A158692.P6681693369097695364.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
