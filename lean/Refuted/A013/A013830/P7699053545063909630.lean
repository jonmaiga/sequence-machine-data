-- n = 34
import Prog.A013.A0138
import Mathlib.Tactic

open SequenceMachineLib

/-- A013830(n) = 4^(5*n+1). The program takes the exponent `(2*n) % 67`, and 2*34 = 68: at 34 it gives 4*32^1 = 128, the
sequence is 4^171. -/
theorem A013830.P7699053545063909630.incorrect : ¬ A013830.P7699053545063909630.Spec := by
  intro h
  have := h 34
  simp only [A013830, A013830.P7699053545063909630.a, A013830.P647347822768287833.a, memo] at this
  norm_num at this
