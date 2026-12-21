import Prog.A017.A0170

/-- A017051: a(n) = (7*n + 5)^11. -/
theorem A017051.anchor (n : ℕ) :
    A017051 n = (7 * (n : ℤ) + 5) ^ 11 := by
  try unfold A017051
  try unfold A017051.P89220755062270088.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
