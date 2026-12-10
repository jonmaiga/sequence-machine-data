import Prog.A017.A0175
import Mathlib.Tactic

open SequenceMachineLib

namespace A017548

theorem P15271660604294241914.correct : P15271660604294241914.Spec := by
  intro n
  show Real.sqrt ((((12 * n + 2) ^ 8 : ℕ) : ℤ) : ℝ) = ((((12 * n + 2) ^ 4 : ℕ) : ℤ) : ℝ)
  push_cast
  rw [show (8 : ℕ) = 4 * 2 by norm_num, pow_mul]
  apply Real.sqrt_sq
  positivity

end A017548
