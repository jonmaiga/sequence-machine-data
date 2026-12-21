import Prog.A017.A0176

/-- A017640: a(n) = (12*n + 9)^12. -/
theorem A017640.anchor (n : ℕ) :
    A017640 n = (12 * (n : ℤ) + 9) ^ 12 := by
  try unfold A017640
  try unfold A017640.P3303443081599856914.a
  try unfold A017634
  try unfold A017634.P17286727230947489102.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
