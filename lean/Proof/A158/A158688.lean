import Prog.A158.A1586

/-- A158688: a(n) = 1089*n^2 + 33. -/
theorem A158688.anchor (n : ℕ) :
    A158688 n = 1089 * (n : ℤ) ^ 2 + 33 := by
  try unfold A158688
  try unfold A158688.P10399598424150525383.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
