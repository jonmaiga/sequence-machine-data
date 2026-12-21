import Prog.A017.A0171

/-- A017111: a(n) = (8*n+3)^11. -/
theorem A017111.anchor (n : ℕ) :
    A017111 n = (8 * (n : ℤ) + 3) ^ 11 := by
  try unfold A017111
  try unfold A017111.P2389348200288540111.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
