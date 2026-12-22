import Prog.A153.A1538

/-- A153814: a(n) = 1001*n. -/
theorem A153814.anchor (n : ℕ) :
    A153814 (n + 1) = 1001 * (n + 1 : ℤ) := by
  try unfold A153814
  try unfold A153814.P11607196311472420382.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
