import Prog.A017.A0175

/-- A017555: a(n) = (12*n + 2)^11. -/
theorem A017555.anchor (n : ℕ) :
    A017555 n = (12 * (n : ℤ) + 2) ^ 11 := by
  try unfold A017555
  try unfold A017555.P9206210978306882125.a
  try unfold A017555.P9206210978306882125.f1
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
