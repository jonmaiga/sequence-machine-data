import Prog.A157.A1577

/-- A157757: a(n) = 2809*n^2 - 4618*n + 1898. -/
theorem A157757.anchor (n : ℕ) :
    A157757 (n + 1) = 2809 * (n + 1 : ℤ) ^ 2 - 4618 * (n + 1 : ℤ) + 1898 := by
  try unfold A157757
  try unfold A157757.P11723242960901304847.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
