import Prog.A017.A0172

/-- A017244: a(n) = (9*n + 6)^12. -/
theorem A017244.anchor (n : ℕ) :
    A017244 n = (9 * (n : ℤ) + 6) ^ 12 := by
  try unfold A017244
  try unfold A017244.P14991091269822425955.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
