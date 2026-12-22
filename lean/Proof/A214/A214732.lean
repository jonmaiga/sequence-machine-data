import Prog.A214.A2147

/-- A214732: a(n) = 25*n^2 + 15*n + 1021. -/
theorem A214732.anchor (n : ℕ) :
    A214732 n = 25 * (n : ℤ) ^ 2 + 15 * (n : ℤ) + 1021 := by
  try unfold A214732
  try unfold A214732.P15126367615606309258.a
  try unfold A158060
  try unfold A158060.P3137405967941569339.a
  try unfold A202018
  try unfold A202018.P5130107977223247330.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals try simp (disch := omega) only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.cast_sub,
    Int.toNat_of_nonneg, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
