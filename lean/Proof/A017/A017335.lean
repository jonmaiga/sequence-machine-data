import Prog.A017.A0173
import Mathlib.Tactic

open SequenceMachineLib

namespace A017335

theorem P3901542595159311642.correct : P3901542595159311642.Spec := by
  intro n
  show ((((10 * n + 5) ^ 8 : ℕ) : ℤ) : ℚ) / (((10 * n + 5 : ℕ) : ℤ) : ℚ) = ((((10 * n + 5) ^ 7 : ℕ) : ℤ) : ℚ)
  have hne : (10 * (n : ℚ) + 5) ≠ 0 := by positivity
  push_cast
  field_simp <;> ring

end A017335
