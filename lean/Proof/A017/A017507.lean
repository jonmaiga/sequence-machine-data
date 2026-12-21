import Prog.A017.A0175

/-- A017507: a(n) = (11*n + 9)^11. -/
theorem A017507.anchor (n : ℕ) :
    A017507 n = (11 * (n : ℤ) + 9) ^ 11 := by
  try unfold A017507
  try unfold A017507.P15911326435497819495.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
