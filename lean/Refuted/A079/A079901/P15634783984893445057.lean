-- n = 2079
import Prog.A079.A0799
import Mathlib.Tactic

open SequenceMachineLib

private theorem tri_row {n r : ℕ} (h1 : (2 * r + 1) ^ 2 ≤ 8 * n + 1) (h2 : 8 * n + 1 < (2 * r + 3) ^ 2) : triRow n = r := by
  have a : 2 * r + 1 ≤ Nat.sqrt (8 * n + 1) := Nat.le_sqrt'.mpr h1
  have b : Nat.sqrt (8 * n + 1) < 2 * r + 3 := Nat.sqrt_lt'.mpr h2
  rw [triRow]; omega

private theorem r2079 : triRow 2079 = 63 := tri_row (by norm_num) (by norm_num)

private theorem c2079 : triCol 2079 = 63 := by rw [triCol, r2079]

/-- The exponent is below 63, so the power is too small. -/
private theorem zpow_small {b : ℚ} (hb : 1 < b) (x : ℤ) : b ^ (Int.tmod x 63) < b ^ (63 : ℕ) := by
  have l : Int.tmod x 63 < 63 := Int.tmod_lt_of_pos _ (by norm_num)
  have := zpow_lt_zpow_right₀ hb l
  exact_mod_cast this

private theorem a003056_val : A003056 2079 = 63 := by
  have e : ⌊(Real.sqrt (1 + 8 * ((2079 : ℕ) : ℝ)) - 1) / 2⌋ = 63 := by
    have a : (127 : ℝ) ≤ Real.sqrt (1 + 8 * ((2079 : ℕ) : ℝ)) := Real.le_sqrt_of_sq_le (by norm_num)
    have b : Real.sqrt (1 + 8 * ((2079 : ℕ) : ℝ)) < 129 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    generalize Real.sqrt (1 + 8 * ((2079 : ℕ) : ℝ)) = x at a b
    rw [Int.floor_eq_iff]; constructor
    · push_cast; linarith
    · push_cast; linarith
  simp only [A003056, A003056.P5318256527314048597.a, memo]
  exact e

/-- The term at 2079 is T(63, 63) = 63^63. The program takes the exponent `% 63`, so it gives a smaller power of 63. -/
theorem A079901.P15634783984893445057.incorrect : ¬ A079901.P15634783984893445057.Spec := by
  intro h
  have := h 2079
  simp only [A079901.P15634783984893445057.a, A079901, A079901.P10366005500401989366.a, memo, a003056_val, r2079, c2079] at this
  have l := zpow_small (b := ((63 : ℤ) : ℚ)) (by norm_num) (A057554 (2 * 2079 + 1))
  rw [this] at l
  push_cast at l
  exact lt_irrefl _ l
