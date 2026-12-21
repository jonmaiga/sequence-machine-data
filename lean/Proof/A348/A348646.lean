import Prog.A348.A3486

/-- A348646: a(n) = (72*n + 5)*(1296*n^2 + 153*n + 4). -/
theorem A348646.anchor (n : ℕ) :
    A348646 n = (72 * (n : ℤ) + 5) * (1296 * (n : ℤ) ^ 2 + 153 * (n : ℤ) + 4) := by
  try unfold A348646
  try unfold A348646.P404398735262539910.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
