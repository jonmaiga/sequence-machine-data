-- n = 2079
import Prog.A090.A0906
import Mathlib.Tactic

open SequenceMachineLib

private theorem tri_row {n r : ℕ} (h1 : (2 * r + 1) ^ 2 ≤ 8 * n + 1) (h2 : 8 * n + 1 < (2 * r + 3) ^ 2) : triRow n = r := by
  have a : 2 * r + 1 ≤ Nat.sqrt (8 * n + 1) := Nat.le_sqrt'.mpr h1
  have b : Nat.sqrt (8 * n + 1) < 2 * r + 3 := Nat.sqrt_lt'.mpr h2
  rw [triRow]; omega

private theorem r2079 : triRow 2079 = 63 := tri_row (by norm_num) (by norm_num)

private theorem c2079 : triCol 2079 = 63 := by rw [triCol, r2079]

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

private theorem choose_lt_half {n : ℕ} (k m : ℕ) (hkm : k < m) (hm : 2 * m ≤ n) : Nat.choose n k < Nat.choose n m := by
  induction m with
  | zero => omega
  | succ m ih =>
    have step : Nat.choose n m < Nat.choose n (m + 1) := by
      have e := Nat.choose_succ_right_eq n m
      have p : 0 < Nat.choose n m := Nat.choose_pos (by omega)
      by_contra hc
      have hc := Nat.le_of_not_lt hc
      have : n.choose m * (n - m) ≤ n.choose m * (m + 1) := by rw [← e]; exact Nat.mul_le_mul_right _ hc
      have := Nat.le_of_mul_le_mul_left this p
      omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkm with h | h
    · exact lt_trans (ih h (by omega)) step
    · rw [h]; exact step

/-- The term at 2079 is T(63, 63) = C(63^2, 63). The program takes the lower number `% 63`, and C(63^2, k) is smaller
for every k < 63. -/
theorem A090642.P15471546821946872125.incorrect : ¬ A090642.P15471546821946872125.Spec := by
  intro h
  have := h 2079
  simp only [A090642.P15471546821946872125.a, A090642, A090642.P17112568636153762116.a, memo, a003056_val, r2079, c2079] at this
  have l : Int.tmod (A057554 (2 * 2079 + 1)) 63 < 63 := Int.tmod_lt_of_pos _ (by norm_num)
  have hlt := choose_lt_half (n := 63 ^ 2) (Int.tmod (A057554 (2 * 2079 + 1)) 63).toNat 63 (by omega) (by norm_num)
  rw [show ((63 : ℤ) ^ 2).toNat = 63 ^ 2 by norm_num] at this
  have := Int.ofNat.inj this
  omega
