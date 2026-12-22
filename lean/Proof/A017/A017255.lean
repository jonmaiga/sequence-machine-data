import Prog.A017.A0172

/-- A017255: a(n) = (9*n + 7)^11. -/
theorem A017255.anchor (n : ℕ) :
    A017255 n = (9 * (n : ℤ) + 7) ^ 11 := by
  try unfold A017255
  try unfold A017255.P2035852266610283504.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
