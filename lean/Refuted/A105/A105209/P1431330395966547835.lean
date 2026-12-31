-- n = 31255
import Prog.A105.A1052
import Mathlib.Tactic

open SequenceMachineLib

/-- `roundAway` of a nonnegative number. -/
private theorem le_roundAway {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α] [FloorRing α]
    {x : α} {z : ℤ} (h0 : 0 ≤ x) (h : (z : α) ≤ x + 1 / 2) : z ≤ roundAway x := by
  rw [roundAway, ite_eq_left h0]
  exact Int.le_floor.mpr h

/-- 31256 > 31.5^3, so the cube root of 31256 rounds to 32. The program takes the value `% 32`, so it stays below 32. -/
theorem A105209.P1431330395966547835.incorrect : ¬ A105209.P1431330395966547835.Spec := by
  intro h
  have := h 31255
  have l : A105209.P1431330395966547835.a 31255 < 32 := Int.tmod_lt_of_pos _ (by norm_num)
  have r : (32 : ℤ) ≤ A105209 (31255 + 1) := by
    simp only [A105209, A105209.P15258669666792941148.a, memo, Nat.add_sub_cancel]
    have hx : (63 / 2 : ℝ) ≤ (((31255 : ℕ) : ℝ) + 1) ^ (((1 : ℚ) : ℝ) / 3 : ℝ) := by
      have : (63 / 2 : ℝ) = ((63 / 2 : ℝ) ^ (3 : ℝ)) ^ (((1 : ℚ) : ℝ) / 3 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]; norm_num
      rw [this]
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      norm_num
    exact le_roundAway (le_trans (by norm_num) hx) (le_trans (by norm_num) (add_le_add_left hx (1 / 2)))
  omega
