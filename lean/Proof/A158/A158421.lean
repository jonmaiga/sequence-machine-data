import Prog.A158.A1584

/-- A158421: a(n) = 1024*n - 1. -/
theorem A158421.anchor (n : ℕ) :
    A158421 (n + 1) = 1024 * (n + 1 : ℤ) - 1 := by
  try unfold A158421
  try unfold A158421.P15195003673506603109.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
