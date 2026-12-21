import Prog.A017.A0175

/-- A017556: a(n) = (12*n + 2)^12. -/
theorem A017556.anchor (n : ℕ) :
    A017556 n = (12 * (n : ℤ) + 2) ^ 12 := by
  try unfold A017556
  try unfold A017556.P2609406232797829026.a
  try unfold A017550
  try unfold A017550.P18023443094070702974.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
