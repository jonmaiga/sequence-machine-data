import Prog.A119.A1196

open SequenceMachineLib

/-! The canonical program of A119695 is `(n+1)*C(2*n, n+1)^2*A000045(n)`. -/

private theorem choose_step (n : ℕ) :
    (Nat.choose (2 * n) (n + 1) : ℚ) * (n + 1) = (Nat.choose (2 * n) n : ℚ) * n := by
  have h := Nat.choose_succ_right_eq (2 * n) n
  rw [show 2 * n - n = n by omega] at h
  exact_mod_cast h

/-- A119695: the name formula, `F(n)*n^2*binomial(2*n, n)^2/(n+1)` with the Fibonacci numbers F. -/
theorem A119695.anchor (n : ℕ) :
    (A119695 n : ℚ) = (A000045 n : ℚ) * (n : ℚ) ^ 2 * (Nat.choose (2 * n) n : ℚ) ^ 2 / ((n : ℚ) + 1) := by
  have h := choose_step n
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  simp only [A119695, A119695.P15481749714011192177.a, memo_apply]
  push_cast
  rw [eq_div_iff hn]
  linear_combination (A000045 n : ℚ) * ((Nat.choose (2 * n) (n + 1) : ℚ) * (n + 1) + (Nat.choose (2 * n) n : ℚ) * n) * h
