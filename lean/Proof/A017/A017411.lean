import Prog.A017.A0174

/-- A017411: a(n) = (11*n + 1)^11. -/
theorem A017411.anchor (n : ℕ) :
    A017411 n = (11 * (n : ℤ) + 1) ^ 11 := by
  try unfold A017411
  try unfold A017411.P4604156169916274270.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
