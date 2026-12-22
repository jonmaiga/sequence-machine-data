import Prog.A017.A0170

/-- A017063: a(n) = (7*n + 6)^11. -/
theorem A017063.anchor (n : ℕ) :
    A017063 n = (7 * (n : ℤ) + 6) ^ 11 := by
  try unfold A017063
  try unfold A017063.P290385734563068589.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
