import Prog.A017.A0176

/-- A017651: a(n) = (12*n + 10)^11. -/
theorem A017651.anchor (n : ℕ) :
    A017651 n = (12 * (n : ℤ) + 10) ^ 11 := by
  try unfold A017651
  try unfold A017651.P8191038978346872085.a
  try unfold A017641
  try unfold A017641.P7179824184075428685.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
