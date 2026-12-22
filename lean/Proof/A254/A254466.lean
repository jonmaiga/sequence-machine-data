import Prog.A254.A2544

/-- A254466: a(n) = 56*2^n + 20*4^n + 35*3^n + 4*6^n + 10*5^n + 7^n + 84. -/
theorem A254466.anchor (n : ℕ) :
    A254466 n = 56 * 2 ^ n + 20 * 4 ^ n + 35 * 3 ^ n + 4 * 6 ^ n + 10 * 5 ^ n + 7 ^ n + 84 := by
  try unfold A254466
  try unfold A254466.P1393730528840118816.a
  try unfold A254464
  try unfold A254464.P2241084014738837999.a
  try unfold A254145
  try unfold A254145.P1687355752389577353.a
  try unfold A001554
  try unfold A001554.P2025650633643354615.a
  try unfold A254144
  try unfold A254144.P2458627174334544638.a
  try unfold A254463
  try unfold A254463.P7377881334045121171.a
  try unfold A254465
  try unfold A254465.P2742439347687762003.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
