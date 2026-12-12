import Prog.A017.A0173
import Mathlib.Tactic

open SequenceMachineLib

theorem A017311.P268425168024668618.correct : P268425168024668618.Spec := by
  intro n
  show ((((10 * n + 3) ^ 8 : ℕ) : ℤ) : ℚ) / (10 * n + 3 : ℚ) = ((((10 * n + 3) ^ 7 : ℕ) : ℤ) : ℚ)
  have hne : (10 * n + 3 : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp [hne] <;> ring
