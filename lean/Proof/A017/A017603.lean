import Prog.A017.A0176

/-- A017603: a(n) = (12*n + 6)^11. -/
theorem A017603.anchor (n : ℕ) :
    A017603 n = (12 * (n : ℤ) + 6) ^ 11 := by
  try unfold A017603
  try unfold A017603.P6090741614452144813.a
  try unfold A017603.P6090741614452144813.f1
  try unfold A033581
  try unfold A033581.P13583599227635646969.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
