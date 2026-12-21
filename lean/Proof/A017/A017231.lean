import Prog.A017.A0172

/-- A017231: a(n) = (9*n + 5)^11. -/
theorem A017231.anchor (n : ℕ) :
    A017231 n = (9 * (n : ℤ) + 5) ^ 11 := by
  try unfold A017231
  try unfold A017231.P2096428615864588756.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
