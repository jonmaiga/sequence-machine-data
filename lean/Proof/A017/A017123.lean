import Prog.A017.A0171

/-- A017123: a(n) = (8*n + 4)^11. -/
theorem A017123.anchor (n : ℕ) :
    A017123 n = (8 * (n : ℤ) + 4) ^ 11 := by
  try unfold A017123
  try unfold A017123.P33270017883031093.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
