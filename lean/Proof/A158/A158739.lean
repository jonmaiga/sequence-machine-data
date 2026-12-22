import Prog.A158.A1587

/-- A158739: a(n) = 1296*n^2 + 36. -/
theorem A158739.anchor (n : ℕ) :
    A158739 n = 1296 * (n : ℤ) ^ 2 + 36 := by
  try unfold A158739
  try unfold A158739.P3580061092875837422.a
  try unfold A158591
  try unfold A158591.P11450394899068244051.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
