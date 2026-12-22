import Prog.A017.A0174

/-- A017484: a(n) = (11*n + 7)^12. -/
theorem A017484.anchor (n : ℕ) :
    A017484 n = (11 * (n : ℤ) + 7) ^ 12 := by
  try unfold A017484
  try unfold A017484.P13782954593403751981.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
