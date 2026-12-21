import Prog.A157.A1572

/-- A157266: a(n) = 1728*n - 408. -/
theorem A157266.anchor (n : ℕ) :
    A157266 (n + 1) = 1728 * (n + 1 : ℤ) - 408 := by
  try unfold A157266
  try unfold A157266.P533529251911692663.a
  try unfold A135659
  try unfold A135659.P7688879671155450693.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
