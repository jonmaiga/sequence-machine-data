import Prog.A134.A1349

/-- A134960: a(n) = n*453060. -/
theorem A134960.anchor (n : ℕ) :
    A134960 n = (n : ℤ) * 453060 := by
  try unfold A134960
  try unfold A134960.P9973488464711806881.a
  try unfold A135639
  try unfold A135639.P8096291751753090787.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
