import Prog.A016.A0169
import Mathlib.Tactic

open SequenceMachineLib

theorem A016947.P4917409779539581854.correct : P4917409779539581854.Spec := by
  intro n
  show Real.sqrt ((((6 * n + 3) ^ 6 : ℕ) : ℤ) : ℝ) = ((((6 * n + 3) ^ 3 : ℕ) : ℤ) : ℝ)
  push_cast
  rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul]
  apply Real.sqrt_sq
  positivity
