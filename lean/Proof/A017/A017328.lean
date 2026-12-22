import Prog.A017.A0173

/-- A017328: a(n) = (10*n + 4)^12. -/
theorem A017328.anchor (n : ℕ) :
    A017328 n = (10 * (n : ℤ) + 4) ^ 12 := by
  try unfold A017328
  try unfold A017328.P15525347499886685056.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
