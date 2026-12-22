import Prog.A016.A0169

/-- A016944: a(n) = (6*n + 2)^12. -/
theorem A016944.anchor (n : ℕ) :
    A016944 n = (6 * (n : ℤ) + 2) ^ 12 := by
  try unfold A016944
  try unfold A016944.P279167324164384827.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
