-- n = 970299
import Prog.A048.A0487
import Mathlib.Tactic

open SequenceMachineLib

/-- The cube root of 970299 is 99. The program takes the value `% 99`, so it stays below 99. -/
theorem A048766.P1306172603033614752.incorrect : ¬ A048766.P1306172603033614752.Spec := by
  intro h
  have := h 970299
  have l : A048766.P1306172603033614752.a 970299 < 99 := Int.tmod_lt_of_pos _ (by norm_num)
  have r : (99 : ℤ) ≤ A048766 970299 := by
    simp only [A048766, A048766.P11393263195670548898.a, memo]
    refine Int.le_floor.mpr ?_
    have : ((970299 : ℕ) : ℝ) = (99 : ℝ) ^ (3 : ℝ) := by norm_num
    rw [this, ← Real.rpow_mul (by norm_num)]
    norm_num
  omega
