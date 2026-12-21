import Prog.A017.A0174

/-- A017435: a(n) = (11*n + 3)^11. -/
theorem A017435.anchor (n : ℕ) :
    A017435 n = (11 * (n : ℤ) + 3) ^ 11 := by
  try unfold A017435
  try unfold A017435.P12373518380044247319.a
  try unfold A017425
  try unfold A017425.P2855568862637286375.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
