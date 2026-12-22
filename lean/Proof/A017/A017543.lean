import Prog.A017.A0175

/-- A017543: a(n) = (12*n + 1)^11. -/
theorem A017543.anchor (n : ℕ) :
    A017543 n = (12 * (n : ℤ) + 1) ^ 11 := by
  try unfold A017543
  try unfold A017543.P14741278206270986896.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
