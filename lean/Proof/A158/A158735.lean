import Prog.A158.A1587

/-- A158735: a(n) = 1225*n^2 - 35. -/
theorem A158735.anchor (n : ℕ) :
    A158735 (n + 1) = 1225 * (n + 1 : ℤ) ^ 2 - 35 := by
  try unfold A158735
  try unfold A158735.P2286968182331996548.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
