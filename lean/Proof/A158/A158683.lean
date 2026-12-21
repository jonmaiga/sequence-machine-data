import Prog.A158.A1586

/-- A158683: a(n) = 1024*n^2 - 32. -/
theorem A158683.anchor (n : ℕ) :
    A158683 (n + 1) = 1024 * (n + 1 : ℤ) ^ 2 - 32 := by
  try unfold A158683
  try unfold A158683.P7854582827485140561.a
  try unfold A158563
  try unfold A158563.P13902014769167631248.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals try simp (disch := omega) only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.cast_sub,
    Int.toNat_of_nonneg, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
