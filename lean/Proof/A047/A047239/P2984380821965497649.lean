import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `3*n+cos(π*n)` -/
theorem A047239.P2984380821965497649.correct : A047239.P2984380821965497649.Spec := by
  intro n
  have hcos : Real.cos (Real.pi * (n : ℝ)) = (-1 : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ k ih =>
      push_cast
      have hangle : Real.pi * ((k : ℝ) + 1) = Real.pi * (k : ℝ) + Real.pi := by ring
      rw [hangle, Real.cos_add, Real.cos_pi, Real.sin_pi, ih, pow_succ]
      ring
  have hL : P2984380821965497649.a n = (3 * n : ℝ) + Real.cos (Real.pi * (n : ℝ)) := rfl
  have hR : A047239 (n + 1) = (3 * (n : ℤ) - (-1) ^ (n + 1)) := rfl
  rw [hL, hR]
  push_cast
  rw [hcos, pow_succ]
  ring
