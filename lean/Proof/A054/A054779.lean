import Prog.A054.A0547

/-- A054779: a(n) = 6n*(6n-1)*(6n-2)*(6n-3)*(6n-4)*(6n-5). -/
theorem A054779.anchor (n : ℕ) :
    A054779 n = 6 * (n : ℤ) * (6 * (n : ℤ) - 1) * (6 * (n : ℤ) - 2) * (6 * (n : ℤ) - 3) * (6 * (n : ℤ) - 4) * (6 * (n : ℤ) - 5) := by
  try unfold A054779
  try unfold A054779.P15744182192818486596.a
  try unfold A053625
  try unfold A053625.P9911558398274709758.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
