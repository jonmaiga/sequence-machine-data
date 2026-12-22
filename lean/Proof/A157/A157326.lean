import Prog.A157.A1573

/-- A157326: a(n) = 10368*n^2 + 288*n + 1. -/
theorem A157326.anchor (n : ℕ) :
    A157326 (n + 1) = 10368 * (n + 1 : ℤ) ^ 2 + 288 * (n + 1 : ℤ) + 1 := by
  try unfold A157326
  try unfold A157326.P17646832408429129565.a
  try unfold A017533
  try unfold A017533.P146508076441825746.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
