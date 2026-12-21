import Prog.A017.A0170

/-- A017016: a(n) = (7*n + 2)^12. -/
theorem A017016.anchor (n : ℕ) :
    A017016 n = (7 * (n : ℤ) + 2) ^ 12 := by
  try unfold A017016
  try unfold A017016.P10566888825410482382.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
