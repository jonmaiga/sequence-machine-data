-- n = 672400
import Prog.A108.A1085
import Mathlib.Tactic

open SequenceMachineLib

/-- In A108582 the number k appears k^3 times, and 1^3 + ... + 40^3 = 672400, so 41 follows. The program takes the value
`% 41`, so it stays below 41. -/
theorem A108582.P12669822655515681891.incorrect : ¬ A108582.P12669822655515681891.Spec := by
  intro h
  have := h 672400
  have l : A108582.P12669822655515681891.a 672400 < 41 := by
    rw [A108582.P12669822655515681891.a, memo]; exact Nat.mod_lt _ (by norm_num)
  have r : (40 : ℤ) < A108582 (672400 + 1) := by
    simp only [A108582, A108582.P3256571617680340629.a, memo, Nat.add_sub_cancel]
    refine Int.lt_ceil.mpr ?_
    have hy : (820 : ℝ) < Real.sqrt (((672400 : ℕ) : ℝ) + 1) := by
      refine Real.lt_sqrt_of_sq_lt ?_
      norm_num
    have hx : (81 : ℝ) < Real.sqrt (8 * Real.sqrt (((672400 : ℕ) : ℝ) + 1) + 1) := by
      refine Real.lt_sqrt_of_sq_lt ?_
      generalize Real.sqrt (((672400 : ℕ) : ℝ) + 1) = y at hy ⊢
      linarith
    generalize Real.sqrt (8 * Real.sqrt (((672400 : ℕ) : ℝ) + 1) + 1) = x at hx ⊢
    push_cast
    linarith
  omega
