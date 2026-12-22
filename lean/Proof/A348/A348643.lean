import Prog.A348.A3486

/-- A348643: a(n) = (16*n + 1)*(2592*n^2 + 288*n + 7). -/
theorem A348643.anchor (n : ℕ) :
    A348643 n = (16 * (n : ℤ) + 1) * (2592 * (n : ℤ) ^ 2 + 288 * (n : ℤ) + 7) := by
  try unfold A348643
  try unfold A348643.P12611216607101264373.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
