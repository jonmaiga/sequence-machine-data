-- n = 2081
import Prog.A095.A0958
import Mathlib.Tactic

open SequenceMachineLib

private theorem roundAway_int {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α] [FloorRing α] (z : ℤ) :
    roundAway (z : α) = z := by
  have h1 : ⌊(1 / 2 : α)⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
  rw [roundAway]
  split_ifs
  · rw [Int.floor_intCast_add, h1, add_zero]
  · rw [← Int.cast_neg, Int.floor_intCast_add, h1, add_zero, neg_neg]

private theorem roundAway_eq {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α] [FloorRing α] {x : α} (z : ℤ)
    (h : x = (z : α)) : roundAway x = z := by rw [h, roundAway_int]

private theorem tri_row {n r : ℕ} (h1 : (2 * r + 1) ^ 2 ≤ 8 * n + 1) (h2 : 8 * n + 1 < (2 * r + 3) ^ 2) : triRow n = r := by
  have a : 2 * r + 1 ≤ Nat.sqrt (8 * n + 1) := Nat.le_sqrt'.mpr h1
  have b : Nat.sqrt (8 * n + 1) < 2 * r + 3 := Nat.sqrt_lt'.mpr h2
  rw [triRow]; omega

private theorem r2081 : triRow 2081 = 64 := tri_row (by norm_num) (by norm_num)

private theorem c2081 : triCol 2081 = 1 := by rw [triCol, r2081]

/-- The term at 2081 is T(65, 2) = 2^(63^2). The program takes the 63 `% 63` before it squares it, so its exponent is
below 63^2. -/
theorem A095836.P11224257228441792304.incorrect : ¬ A095836.P11224257228441792304.Spec := by
  intro h
  have := h 2081
  have hb : A002260 (2081 + 1) = 2 := by
    simp only [A002260, A002260.P9170571874073898642.a, memo, Nat.add_sub_cancel, c2081]; norm_num
  have hr : A095836 (2081 + 1) = 2 ^ (63 ^ 2) := by
    simp only [A095836, A095836.P3357459531401874323.a, memo, Nat.add_sub_cancel, c2081, r2081]
    rw [show ((((64 : ℕ) : ℤ) + 1 - (((1 : ℕ) : ℤ) + 1)) ^ 2) = ((63 ^ 2 : ℕ) : ℤ) by norm_num, zpow_natCast]
    generalize 63 ^ 2 = k
    exact roundAway_eq _ (by push_cast; norm_num)
  simp only [A095836.P11224257228441792304.a, memo, hb, hr] at this
  have l : Int.tmod (A057554 (2081 + 2 + 2081)) 63 < 63 := Int.tmod_lt_of_pos _ (by norm_num)
  have l' : -63 < Int.tmod (A057554 (2081 + 2 + 2081)) 63 := Int.lt_tmod_of_pos _ (by norm_num)
  have e : (Int.tmod (A057554 (2081 + 2 + 2081)) 63) ^ 2 < ((63 ^ 2 : ℕ) : ℤ) := by
    push_cast; nlinarith
  have lt := zpow_lt_zpow_right₀ (show (1 : ℚ) < 2 by norm_num) e
  rw [zpow_natCast] at lt
  generalize 63 ^ 2 = k at this lt
  generalize Int.tmod (A057554 (2081 + 2 + 2081)) 63 ^ 2 = t at this lt
  push_cast at this
  exact absurd this lt.ne
