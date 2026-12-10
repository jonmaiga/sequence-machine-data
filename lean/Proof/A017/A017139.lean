import Prog.A017.A0171
import Mathlib.Tactic

open SequenceMachineLib

namespace A017139

theorem P3474284204167287749.correct : P3474284204167287749.Spec := by
  intro n
  show ((((8 * n + 6) ^ 4 : ℕ) : ℤ) : ℚ) / (8 * n + 6 : ℚ) = ((((8 * n + 6) ^ 3 : ℕ) : ℤ) : ℚ)
  push_cast
  have hx : (0 : ℚ) < 8 * (n : ℚ) + 6 := by positivity
  rw [div_eq_iff hx.ne']
  ring

end A017139
