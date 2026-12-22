import Prog.A157.A1571

/-- A157110: a(n) = 1681*n^2 - 2606*n + 1010. -/
theorem A157110.anchor (n : ℕ) :
    A157110 (n + 1) = 1681 * (n + 1 : ℤ) ^ 2 - 2606 * (n + 1 : ℤ) + 1010 := by
  try unfold A157110
  try unfold A157110.P290892981404315878.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
