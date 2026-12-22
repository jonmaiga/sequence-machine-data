import Prog.A254.A2541

/-- A254145: a(n) = 1*7^n + 2*6^n + 3*5^n + 4*4^n + 5*3^n + 6*2^n + 7*1^n. -/
theorem A254145.anchor (n : ℕ) :
    A254145 n = 1 * 7 ^ n + 2 * 6 ^ n + 3 * 5 ^ n + 4 * 4 ^ n + 5 * 3 ^ n + 6 * 2 ^ n + 7 * 1 ^ n := by
  try unfold A254145
  try unfold A254145.P1687355752389577353.a
  try unfold A001554
  try unfold A001554.P2025650633643354615.a
  try unfold A254144
  try unfold A254144.P2458627174334544638.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
