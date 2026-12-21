import Prog.A017.A0175

/-- A017591: a(n) = (12*n + 5)^11. -/
theorem A017591.anchor (n : ℕ) :
    A017591 n = (12 * (n : ℤ) + 5) ^ 11 := by
  try unfold A017591
  try unfold A017591.P4204010285185150958.a
  try unfold A017591.P4204010285185150958.f1
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
