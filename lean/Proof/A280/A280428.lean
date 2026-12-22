import Prog.A280.A2804

/-- A280428: a(n) = 1729*n^3. -/
theorem A280428.anchor (n : ℕ) :
    A280428 (n + 1) = 1729 * (n + 1 : ℤ) ^ 3 := by
  try unfold A280428
  try unfold A280428.P4815761797308640122.a
  try unfold A017163
  try unfold A017163.P1984859547303529045.a
  try unfold A017271
  try unfold A017271.P16549421429603654595.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
