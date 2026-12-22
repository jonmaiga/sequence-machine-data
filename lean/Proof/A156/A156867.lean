import Prog.A156.A1568

/-- A156867: a(n) = 729000*n - 180. -/
theorem A156867.anchor (n : ℕ) :
    A156867 (n + 1) = 729000 * (n + 1 : ℤ) - 180 := by
  try unfold A156867
  try unfold A156867.P8182002247218982958.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
