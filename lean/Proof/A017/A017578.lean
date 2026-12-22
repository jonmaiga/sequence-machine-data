import Prog.A017.A0175

/-- A017578: a(n) = (12*n + 4)^10. -/
theorem A017578.anchor (n : ℕ) :
    A017578 n = (12 * (n : ℤ) + 4) ^ 10 := by
  try unfold A017578
  try unfold A017578.P15039132430599034551.a
  try unfold A017570
  try unfold A017570.P8593875747358616596.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
