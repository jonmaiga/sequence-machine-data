import Prog.A060.A0605

/-- A060566: a(n) = n^2 - 79*n + 1601. -/
theorem A060566.anchor (n : ℕ) :
    A060566 n = (n : ℤ) ^ 2 - 79 * (n : ℤ) + 1601 := by
  try unfold A060566
  try unfold A060566.P14043830661255054793.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
