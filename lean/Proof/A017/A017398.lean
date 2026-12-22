import Prog.A017.A0173

/-- A017398: a(n) = (11*n)^10. -/
theorem A017398.anchor (n : ℕ) :
    A017398 n = (11 * (n : ℤ)) ^ 10 := by
  try unfold A017398
  try unfold A017398.P12839066330689732383.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
