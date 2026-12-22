import Prog.A158.A1587

/-- A158741: a(n) = 1369*n^2 + 37. -/
theorem A158741.anchor (n : ℕ) :
    A158741 n = 1369 * (n : ℤ) ^ 2 + 37 := by
  try unfold A158741
  try unfold A158741.P14953635321000361099.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
