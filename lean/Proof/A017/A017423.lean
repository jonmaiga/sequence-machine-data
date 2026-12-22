import Prog.A017.A0174

/-- A017423: a(n) = (11*n + 2)^11. -/
theorem A017423.anchor (n : ℕ) :
    A017423 n = (11 * (n : ℤ) + 2) ^ 11 := by
  try unfold A017423
  try unfold A017423.P13044590355708110744.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
