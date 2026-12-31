-- n = 95
import Prog.A173.A1732
import Mathlib.Tactic

open SequenceMachineLib

/-- A173235(n) = n^(n-1) + n - 1. The program has the base `(n+1) % 96`, which is 0 at 95: it gives 95, the sequence is
96^95 + 95. -/
theorem A173235.P7636955007227705383.incorrect : ¬ A173235.P7636955007227705383.Spec := by
  intro h
  have := h 95
  simp only [A173235, A173235.P7636955007227705383.a, A173235.P9947181912770199519.a, memo] at this
  norm_num at this
