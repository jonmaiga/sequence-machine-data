import Prog.A017.A0171

/-- A017112: a(n) = (8*n+3)^12. -/
theorem A017112.anchor (n : ℕ) :
    A017112 n = (8 * (n : ℤ) + 3) ^ 12 := by
  try unfold A017112
  try unfold A017112.P7161101252371430343.a
  repeat rw [SequenceMachineLib.memo_apply]
  repeat rw [Nat.add_sub_cancel]
  all_goals push_cast
  all_goals first | ring | (rw [← mul_pow]; norm_num) | (rw [pow_mul']; norm_num)
