import Prog.A016.A0168

/-- A016884: a(n) = (5*n + 2)^12. -/
theorem A016884.anchor (n : ℕ) :
    A016884 n = (5 * (n : ℤ) + 2) ^ 12 := by
  try unfold A016884
  try unfold A016884.P4736742285095752556.a
  try unfold A016878
  try unfold A016878.P5221297515916649507.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
