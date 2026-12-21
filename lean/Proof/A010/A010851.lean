import Prog.A010.A0108

/-- A010851: Constant sequence: a(n) = 12. -/
theorem A010851.anchor (n : ℕ) :
    A010851 n = 12 := by
  try unfold A010851
  try unfold A010851.P16911479096933541116.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
