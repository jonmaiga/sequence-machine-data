import Prog.A017.A0174

/-- A017412: a(n) = (11*n + 1)^12. -/
theorem A017412.anchor (n : ℕ) :
    A017412 n = (11 * (n : ℤ) + 1) ^ 12 := by
  try unfold A017412
  try unfold A017412.P9644042148305479113.a
  try unfold A017406
  try unfold A017406.P5350902470863744699.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
