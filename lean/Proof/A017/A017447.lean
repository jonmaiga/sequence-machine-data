import Prog.A017.A0174

/-- A017447: a(n) = (11*n + 4)^11. -/
theorem A017447.anchor (n : ℕ) :
    A017447 n = (11 * (n : ℤ) + 4) ^ 11 := by
  try unfold A017447
  try unfold A017447.P3186392770209355938.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
