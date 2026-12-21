import Prog.A017.A0171

/-- A017160: a(n) = (8*n + 7)^12. -/
theorem A017160.anchor (n : ℕ) :
    A017160 n = (8 * (n : ℤ) + 7) ^ 12 := by
  try unfold A017160
  try unfold A017160.P342193807475213052.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
