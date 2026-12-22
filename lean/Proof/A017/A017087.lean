import Prog.A017.A0170

/-- A017087: a(n) = (8*n + 1)^11. -/
theorem A017087.anchor (n : ℕ) :
    A017087 n = (8 * (n : ℤ) + 1) ^ 11 := by
  try unfold A017087
  try unfold A017087.P200857908684997126.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
