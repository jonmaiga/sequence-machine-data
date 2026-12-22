import Prog.A017.A0171

/-- A017135: a(n) = (8*n + 5)^11. -/
theorem A017135.anchor (n : ℕ) :
    A017135 n = (8 * (n : ℤ) + 5) ^ 11 := by
  try unfold A017135
  try unfold A017135.P4221979891512259344.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
