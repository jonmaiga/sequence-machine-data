import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(A113801(n+1)/2)` -/
theorem A047335.P4237561910941439854.correct : A047335.P4237561910941439854.Spec := by
  have hB0 : A113801.P11387318838671763722.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1, 13] (fun n a => a (n - 2) + 14) (n := 0) (by decide)
    simpa [A113801.P11387318838671763722.a] using h
  have hB1 : A113801.P11387318838671763722.a 1 = 13 := by
    have h := SequenceMachineLib.rec_of_lt [1, 13] (fun n a => a (n - 2) + 14) (n := 1) (by decide)
    simpa [A113801.P11387318838671763722.a] using h
  have hBstep : ∀ n, 2 ≤ n → A113801.P11387318838671763722.a n = A113801.P11387318838671763722.a (n - 2) + 14 := by
    intro n hn
    have hlt : n - 2 < n := by omega
    have h := SequenceMachineLib.rec_of_le [1, 13] (fun n a => a (n - 2) + 14) (n := n) (by simp; omega)
    simpa [A113801.P11387318838671763722.a, hlt] using h
  have hBpair : ∀ k, A113801.P11387318838671763722.a (2 * k) = 1 + 14 * k ∧ A113801.P11387318838671763722.a (2 * k + 1) = 13 + 14 * k := by
    intro k
    induction k with
    | zero => exact ⟨by simpa using hB0, by simpa using hB1⟩
    | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih
      constructor
      · have hs := hBstep (2 * k + 2) (by omega)
        rw [show 2 * k + 2 - 2 = 2 * k by omega, ih0] at hs
        rw [show 2 * (k + 1) = 2 * k + 2 by ring, hs]
        ring
      · have hs := hBstep (2 * k + 1 + 2) (by omega)
        rw [show 2 * k + 1 + 2 - 2 = 2 * k + 1 by omega, ih1] at hs
        rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, hs]
        ring
  have hfloor_even : ∀ k : ℕ, ⌊(1 + 14 * (k : ℚ)) / 2⌋ = 7 * (k : ℤ) := by
    intro k
    rw [Int.floor_eq_iff]
    have hk : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    constructor <;> push_cast <;> linarith
  have hfloor_odd : ∀ k : ℕ, ⌊(13 + 14 * (k : ℚ)) / 2⌋ = 7 * (k : ℤ) + 6 := by
    intro k
    rw [Int.floor_eq_iff]
    have hk : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    constructor <;> push_cast <;> linarith
  have hFeven : ∀ k : ℕ, ⌊(A113801 (2 * k + 1) : ℚ) / 2⌋ = 7 * (k : ℤ) := by
    intro k
    have hBk := (hBpair k).1
    have hA : A113801 (2 * k + 1) = ((1 + 14 * k : ℕ) : ℤ) := by
      show ((A113801.P11387318838671763722.a (2 * k) : ℕ) : ℤ) = ((1 + 14 * k : ℕ) : ℤ)
      rw [hBk]
    rw [hA]
    simpa using hfloor_even k
  have hFodd : ∀ k : ℕ, ⌊(A113801 (2 * k + 1 + 1) : ℚ) / 2⌋ = 7 * (k : ℤ) + 6 := by
    intro k
    have hBk := (hBpair k).2
    have hA : A113801 (2 * k + 1 + 1) = ((13 + 14 * k : ℕ) : ℤ) := by
      show ((A113801.P11387318838671763722.a (2 * k + 1) : ℕ) : ℤ) = ((13 + 14 * k : ℕ) : ℤ)
      rw [hBk]
    rw [hA]
    simpa using hfloor_odd k
  have hFrec : ∀ n, 3 ≤ n → ⌊(A113801 (n + 1) : ℚ) / 2⌋ = ⌊(A113801 (n - 1 + 1) : ℚ) / 2⌋ + ⌊(A113801 (n - 2 + 1) : ℚ) / 2⌋ - ⌊(A113801 (n - 3 + 1) : ℚ) / 2⌋ := by
    intro n hn
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      subst hk
      rw [show (m + 2) + (m + 2) - 1 = 2 * (m + 1) + 1 by omega, show (m + 2) + (m + 2) - 2 = 2 * (m + 1) by omega, show (m + 2) + (m + 2) - 3 = 2 * m + 1 by omega, show (m + 2) + (m + 2) = 2 * (m + 2) by ring, hFeven (m + 2), hFodd (m + 1), hFeven (m + 1), hFodd m]
      push_cast
      ring
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      subst hk
      rw [show 2 * (m + 1) + 1 - 1 = 2 * (m + 1) by omega, show 2 * (m + 1) + 1 - 2 = 2 * m + 1 by omega, show 2 * (m + 1) + 1 - 3 = 2 * m by omega, hFodd (m + 1), hFeven (m + 1), hFodd m, hFeven m]
      push_cast
      ring
  have g0 : ([0, 6, 1] : List ℤ).getD 0 0 = 0 := rfl
  have g1 : ([0, 6, 1] : List ℤ).getD 1 0 = 6 := rfl
  have g2 : ([0, 6, 1] : List ℤ).getD 2 0 = 1 := rfl
  have d1 : ([1, -1, -1, 1] : List ℤ).getD 1 0 = -1 := rfl
  have d2 : ([1, -1, -1, 1] : List ℤ).getD 2 0 = -1 := rfl
  have d3 : ([1, -1, -1, 1] : List ℤ).getD 3 0 = 1 := rfl
  have hC0 : SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] 0 = 0 := by
    simpa [g0] using SequenceMachineLib.ogf_zero [0, 6, 1] [1, -1, -1, 1]
  have hC1 : SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] 1 = 6 := by
    have h := SequenceMachineLib.ogf_apply [0, 6, 1] [1, -1, -1, 1] 1
    simpa [Finset.sum_range_succ, g0, g1, d1, hC0] using h
  have hC2 : SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] 2 = 7 := by
    have h := SequenceMachineLib.ogf_apply [0, 6, 1] [1, -1, -1, 1] 2
    simpa [Finset.sum_range_succ, g0, g1, g2, d1, d2, hC0, hC1] using h
  have hCrec : ∀ n, 3 ≤ n → SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] n = SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] (n - 1) + SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] (n - 2) - SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] (n - 3) := by
    intro n hn
    have h := SequenceMachineLib.ogf_eq_lags [0, 6, 1] [1, -1, -1, 1] n (by simp; omega) (by simp; omega)
    simp [Finset.sum_range_succ, d1, d2, d3] at h
    omega
  have key : ∀ n, ⌊(A113801 (n + 1) : ℚ) / 2⌋ = SequenceMachineLib.ogf [0, 6, 1] [1, -1, -1, 1] n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 3
      · interval_cases n
        · simpa [hC0] using hFeven 0
        · simpa [hC1] using hFodd 0
        · simpa [hC2] using hFeven 1
      · push_neg at hn
        rw [hFrec n hn, ih (n - 1) (by omega), ih (n - 2) (by omega), ih (n - 3) (by omega), hCrec n hn]
  intro n
  exact key n
