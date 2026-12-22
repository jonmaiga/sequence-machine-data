import Prog.A017.A0174

/-- A017459: a(n) = (11*n + 5)^11. -/
theorem A017459.anchor (n : ℕ) :
    A017459 n = (11 * (n : ℤ) + 5) ^ 11 := by
  try unfold A017459
  try unfold A017459.P7776906315249275401.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
