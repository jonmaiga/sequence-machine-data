import Prog.A017.A0170

/-- A017015: a(n) = (7*n + 2)^11. -/
theorem A017015.anchor (n : ℕ) :
    A017015 n = (7 * (n : ℤ) + 2) ^ 11 := by
  try unfold A017015
  try unfold A017015.P10651832659563860142.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
