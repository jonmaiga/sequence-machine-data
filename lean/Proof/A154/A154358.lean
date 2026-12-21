import Prog.A154.A1543

/-- A154358: a(n) = 1250*n^2 - 1800*n + 649. -/
theorem A154358.anchor (n : ℕ) :
    A154358 n = 1250 * (n : ℤ) ^ 2 - 1800 * (n : ℤ) + 649 := by
  try unfold A154358
  try unfold A154358.P10512341012428131107.a
  try unfold A154355
  try unfold A154355.P16520686240140108538.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
