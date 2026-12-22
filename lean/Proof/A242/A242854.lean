import Prog.A242.A2428

/-- A242854: a(n) = 512*n^9 - 1024*n^7 + 672*n^5 - 160*n^3 + 10*n. -/
theorem A242854.anchor (n : ℕ) :
    A242854 n = 512 * (n : ℤ) ^ 9 - 1024 * (n : ℤ) ^ 7 + 672 * (n : ℤ) ^ 5 - 160 * (n : ℤ) ^ 3 + 10 * (n : ℤ) := by
  try unfold A242854
  try unfold A242854.P8183375094934119055.a
  try unfold A242852
  try unfold A242852.P4016982886622230275.a
  try unfold A242853
  try unfold A242853.P16621046372786615630.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
