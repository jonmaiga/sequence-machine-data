import Prog.A017.A0172

/-- A017279: a(n) = (10*n)^11. -/
theorem A017279.anchor (n : ℕ) :
    A017279 n = (10 * (n : ℤ)) ^ 11 := by
  try unfold A017279
  try unfold A017279.P15168969798313375793.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
