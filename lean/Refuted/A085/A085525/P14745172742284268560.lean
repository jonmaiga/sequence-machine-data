-- n = 37
import Prog.A085.A0855
import Mathlib.Tactic

open SequenceMachineLib

/-- A085525(n) = n^(2*n+2). The program has the base `n % 37`, so it is 0 at 37. -/
theorem A085525.P14745172742284268560.incorrect : ¬ A085525.P14745172742284268560.Spec := by
  intro h
  have := h 37
  simp only [A085525, A085525.P14745172742284268560.a, A085525.P9608829913237004001.a, memo] at this
  norm_num at this
