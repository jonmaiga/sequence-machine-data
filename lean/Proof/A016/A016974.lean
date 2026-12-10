import Prog.A016.A0169
import Mathlib.Tactic

open SequenceMachineLib

namespace A016974

theorem P9626756380676085812.correct : P9626756380676085812.Spec := by
  intro n
  show Real.sqrt ((((6 * n + 5) ^ 12 : ℕ) : ℤ) : ℝ) = ((((6 * n + 5) ^ 6 : ℕ) : ℤ) : ℝ)
  push_cast
  have h12 : (12 : ℕ) = 6 * 2 := by norm_num
  rw [h12, pow_mul]
  apply Real.sqrt_sq
  positivity

end A016974
