import Prog.A017.A0171

/-- A017195: a(n) = (9*n + 2)^11. -/
theorem A017195.anchor (n : ℕ) :
    A017195 n = (9 * (n : ℤ) + 2) ^ 11 := by
  try unfold A017195
  try unfold A017195.P2601550319109587455.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
