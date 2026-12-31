-- n = 5931641
import Prog.A004.A0042
import Mathlib.Tactic

open SequenceMachineLib

/-- `roundAway` of a nonnegative number. -/
private theorem le_roundAway {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α] [FloorRing α]
    {x : α} {z : ℤ} (h0 : 0 ≤ x) (h : (z : α) ≤ x + 1 / 2) : z ≤ roundAway x := by
  rw [roundAway, ite_eq_left h0]
  exact Int.le_floor.mpr h

/-- A004257(n) = round(log_2(n)) reaches 23 at 5931642, since 5931642^2 > 2^45. The program takes the value `% 23`, so
it stays below 23. -/
theorem A004257.P17015246830971719609.incorrect : ¬ A004257.P17015246830971719609.Spec := by
  intro h
  have := h 5931641
  have l : A004257.P17015246830971719609.a 5931641 < 23 := Int.tmod_lt_of_pos _ (by norm_num)
  have r : (23 : ℤ) ≤ A004257 (5931641 + 1) := by
    simp only [A004257, A004257.P17307970520050706458.a, memo, Nat.add_sub_cancel]
    have hx : (45 / 2 : ℝ) ≤ Real.logb 2 (((5931641 : ℕ) : ℝ) + 1) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
      have h2 : ((2 : ℝ) ^ (45 / 2 : ℝ)) ^ 2 = 2 ^ 45 := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (45 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast 2 45]
        norm_num
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [h2]; norm_num
    exact le_roundAway (le_trans (by norm_num) hx) (le_trans (by norm_num) (add_le_add_left hx (1 / 2)))
  omega
