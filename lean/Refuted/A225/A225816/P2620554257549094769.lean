-- n = 2208
import Prog.A225.A2258
import Mathlib.Tactic

open SequenceMachineLib

private theorem tri_row {n r : ℕ} (h1 : (2 * r + 1) ^ 2 ≤ 8 * n + 1) (h2 : 8 * n + 1 < (2 * r + 3) ^ 2) : triRow n = r := by
  have a : 2 * r + 1 ≤ Nat.sqrt (8 * n + 1) := Nat.le_sqrt'.mpr h1
  have b : Nat.sqrt (8 * n + 1) < 2 * r + 3 := Nat.sqrt_lt'.mpr h2
  rw [triRow]; omega

private theorem r2208 : triRow 2208 = 65 := tri_row (by norm_num) (by norm_num)

private theorem c2208 : triCol 2208 = 63 := by rw [triCol, r2208]

/-- The exponent is below 63, so the power is too small. -/
private theorem zpow_small {b : ℚ} (hb : 1 < b) (x : ℤ) : b ^ (Int.tmod x 63) < b ^ (63 : ℕ) := by
  have l : Int.tmod x 63 < 63 := Int.tmod_lt_of_pos _ (by norm_num)
  have := zpow_lt_zpow_right₀ hb l
  exact_mod_cast this

/-- The term at 2208 is (2!)^63. The program takes the exponent `% 63`, so it gives a smaller power of 2. -/
theorem A225816.P2620554257549094769.incorrect : ¬ A225816.P2620554257549094769.Spec := by
  intro h
  have := h 2208
  have hk : A025581 2208 = 2 := by
    simp only [A025581, A025581.P16112744757063613497.a, memo, r2208, c2208]; norm_num
  simp only [A225816.P2620554257549094769.a, A225816, A225816.P14988072160396161937.a, memo, hk, r2208, c2208] at this
  have l := zpow_small (b := ((Nat.factorial (2 : ℤ).toNat : ℕ) : ℚ)) (by norm_num [Nat.factorial]) (A057554 (2 * 2208 + 1))
  rw [this] at l
  norm_num [Nat.factorial] at l
