import Prog.A100.A1007

/-- A100776: a(n) = 997*n + 1009. -/
theorem A100776.anchor (n : ℕ) :
    A100776 n = 997 * (n : ℤ) + 1009 := by
  try unfold A100776
  try unfold A100776.P9194688046961064193.a
  try unfold A154266
  try unfold A154266.P6416471385405928647.a
  try unfold A362361
  try unfold A362361.P13097921055787029290.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals try simp (disch := omega) only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.cast_sub,
    Int.toNat_of_nonneg, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
