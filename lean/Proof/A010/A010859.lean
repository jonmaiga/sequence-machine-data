import Prog.A010.A0108

/-- A010859: Constant sequence: a(n) = 20. -/
theorem A010859.anchor (n : ℕ) :
    A010859 n = 20 := by
  try unfold A010859
  try unfold A010859.P7622576608205694823.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
