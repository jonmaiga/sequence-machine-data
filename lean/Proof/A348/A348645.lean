import Prog.A348.A3486

/-- A348645: a(n) = (12*n + 1)*(5184*n^2 + 540*n + 13). -/
theorem A348645.anchor (n : ℕ) :
    A348645 n = (12 * (n : ℤ) + 1) * (5184 * (n : ℤ) ^ 2 + 540 * (n : ℤ) + 13) := by
  try unfold A348645
  try unfold A348645.P8845155929259285772.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
