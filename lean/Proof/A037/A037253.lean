import Prog.A037.A0372

/-- A037253: a(n) = n^12*(n^8+n^4+1)*(n^6-1)*(n^2-1). -/
theorem A037253.anchor (n : ℕ) :
    A037253 n = (n : ℤ) ^ 12 * ((n : ℤ) ^ 8 + (n : ℤ) ^ 4 + 1) * ((n : ℤ) ^ 6 - 1) * ((n : ℤ) ^ 2 - 1) := by
  try unfold A037253
  try unfold A037253.P5060817332047630722.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
