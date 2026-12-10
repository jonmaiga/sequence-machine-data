import Prog.A017.A0175
import Mathlib.Tactic

open SequenceMachineLib

namespace A017535

theorem P16605091539099089274.correct : P16605091539099089274.Spec := by
  intro n
  show Real.sqrt ((((12 * n + 1) ^ 6 : ℕ) : ℤ) : ℝ) = ((((12 * n + 1) ^ 3 : ℕ) : ℤ) : ℝ)
  have h : ((((12 * n + 1) ^ 6 : ℕ) : ℤ) : ℝ) = ((((12 * n + 1) ^ 3 : ℕ) : ℤ) : ℝ) ^ 2 := by push_cast; ring
  rw [h]
  apply Real.sqrt_sq
  push_cast
  positivity

end A017535
