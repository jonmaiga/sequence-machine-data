-- n = 2381
import Prog.A371.A3713
import Mathlib.Tactic

open SequenceMachineLib

/-- The sequence is 35 at 2381. The program takes the value `% 35`, so it stays below 35. -/
theorem A371355.P16303953327600393064.incorrect : ¬ A371355.P16303953327600393064.Spec := by
  intro h
  have := h 2381
  have l : A371355.P16303953327600393064.a 2381 < 35 := Int.tmod_lt_of_pos _ (by norm_num)
  have r : (34 : ℤ) < A371355 (2381 + 1) := by
    simp only [A371355, A371355.P4954341584235417044.a, memo, Nat.add_sub_cancel]
    refine Int.lt_ceil.mpr ?_
    have hx : (69 : ℝ) < Real.sqrt (((2 * (((2381 : ℕ) : ℤ) + 1) : ℤ) : ℝ) - 1) := by
      refine Real.lt_sqrt_of_sq_lt ?_
      push_cast; norm_num
    generalize Real.sqrt (((2 * (((2381 : ℕ) : ℤ) + 1) : ℤ) : ℝ) - 1) = x at hx ⊢
    push_cast
    linarith
  omega
