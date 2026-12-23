import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(3, ∑[n])]-1` -/
theorem A047284.P12593833986403673823.correct : A047284.P12593833986403673823.Spec := by
  intro n
  have hf2 : ∀ j : ℕ, P12593833986403673823.f2 j = j := by
    intro j
    simp [P12593833986403673823.f2]
  have hgcd : ∀ y : ℕ, Nat.gcd 3 y = if 3 ∣ y then 3 else 1 := by
    intro y
    by_cases hy : 3 ∣ y
    · rw [if_pos hy]
      exact Nat.dvd_antisymm (Nat.gcd_dvd_left 3 y) (Nat.dvd_gcd dvd_rfl hy)
    · rw [if_neg hy]
      have hprime : Nat.Prime 3 := by norm_num
      rcases (Nat.dvd_prime hprime).mp (Nat.gcd_dvd_left 3 y) with h | h
      · exact h
      · exfalso
        apply hy
        rw [← h]
        exact Nat.gcd_dvd_right 3 y
  have hf_per : ∀ n : ℕ, P12593833986403673823.f1 (n + 3) = P12593833986403673823.f1 n := by
    intro n
    have hsum3 : (∑ j ∈ Finset.range (n + 3 + 1), P12593833986403673823.f2 j) =
        (∑ j ∈ Finset.range (n + 1), P12593833986403673823.f2 j) + (n + 1) + (n + 2) + (n + 3) := by
      simp only [Finset.sum_range_succ, hf2]
    have hequiv : (3 ∣ (∑ j ∈ Finset.range (n + 1), P12593833986403673823.f2 j) + (n + 1) + (n + 2) + (n + 3)) ↔
        3 ∣ (∑ j ∈ Finset.range (n + 1), P12593833986403673823.f2 j) := by
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k - (n + 2), by omega⟩
      · rintro ⟨k, hk⟩
        exact ⟨k + (n + 2), by omega⟩
    simp only [P12593833986403673823.f1, SequenceMachineLib.memo_apply, hsum3, hgcd, hequiv]
  have hf0 : P12593833986403673823.f1 0 = 3 := by
    simp [P12593833986403673823.f1, hf2, Finset.sum_range_succ]
  have hf1v : P12593833986403673823.f1 1 = 1 := by
    simp [P12593833986403673823.f1, hf2, Finset.sum_range_succ]
  have hf2v : P12593833986403673823.f1 2 = 3 := by
    simp [P12593833986403673823.f1, hf2, Finset.sum_range_succ]
  have hf3 : P12593833986403673823.f1 3 = 3 := by
    have h := hf_per 0
    simpa [hf0] using h
  have ha0 : P12593833986403673823.a 0 = 2 := by
    simp [P12593833986403673823.a, hf0, Finset.sum_range_succ]
  have ha1 : P12593833986403673823.a 1 = 3 := by
    simp [P12593833986403673823.a, hf0, hf1v, Finset.sum_range_succ]
  have ha2 : P12593833986403673823.a 2 = 6 := by
    simp [P12593833986403673823.a, hf0, hf1v, hf2v, Finset.sum_range_succ]
  have ha3 : P12593833986403673823.a 3 = 9 := by
    simp [P12593833986403673823.a, hf0, hf1v, hf2v, hf3, Finset.sum_range_succ]
  have hb0 : A047284.P9390719853575627462.a 0 = 2 := by
    simp only [A047284.P9390719853575627462.a]
    exact SequenceMachineLib.rec_of_lt _ _ (show 0 < ([2, 3, 6, 9] : List ℤ).length by decide)
  have hb1 : A047284.P9390719853575627462.a 1 = 3 := by
    simp only [A047284.P9390719853575627462.a]
    exact SequenceMachineLib.rec_of_lt _ _ (show 1 < ([2, 3, 6, 9] : List ℤ).length by decide)
  have hb2 : A047284.P9390719853575627462.a 2 = 6 := by
    simp only [A047284.P9390719853575627462.a]
    exact SequenceMachineLib.rec_of_lt _ _ (show 2 < ([2, 3, 6, 9] : List ℤ).length by decide)
  have hb3 : A047284.P9390719853575627462.a 3 = 9 := by
    simp only [A047284.P9390719853575627462.a]
    exact SequenceMachineLib.rec_of_lt _ _ (show 3 < ([2, 3, 6, 9] : List ℤ).length by decide)
  have key : ∀ n : ℕ, P12593833986403673823.a n = A047284.P9390719853575627462.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
      · have hn4 : 4 ≤ n := by omega
        have hb_rec : A047284.P9390719853575627462.a n =
            A047284.P9390719853575627462.a (n - 1) +
            A047284.P9390719853575627462.a (n - 3) -
            A047284.P9390719853575627462.a (n - 4) := by
          have hle : ([2, 3, 6, 9] : List ℤ).length ≤ n := by
            show 4 ≤ n
            omega
          have h1 : n - 1 < n := by omega
          have h2 : n - 3 < n := by omega
          have h3 : n - 4 < n := by omega
          simp only [A047284.P9390719853575627462.a]
          rw [SequenceMachineLib.rec_of_le _ _ hle]
          simp [h1, h2, h3]
        have ha_rec : P12593833986403673823.a n =
            P12593833986403673823.a (n - 1) + P12593833986403673823.a (n - 3) -
            P12593833986403673823.a (n - 4) := by
          have hSn : (∑ j ∈ Finset.range (n + 1), P12593833986403673823.f1 j) =
              (∑ j ∈ Finset.range ((n - 1) + 1), P12593833986403673823.f1 j) +
              P12593833986403673823.f1 n := by
            rw [show (n - 1) + 1 = n by omega, Finset.sum_range_succ]
          have hS3 : (∑ j ∈ Finset.range ((n - 3) + 1), P12593833986403673823.f1 j) =
              (∑ j ∈ Finset.range ((n - 4) + 1), P12593833986403673823.f1 j) +
              P12593833986403673823.f1 (n - 3) := by
            rw [show (n - 4) + 1 = n - 3 by omega, Finset.sum_range_succ]
          have hpern : P12593833986403673823.f1 n = P12593833986403673823.f1 (n - 3) := by
            have h := hf_per (n - 3)
            rwa [show n - 3 + 3 = n by omega] at h
          simp only [P12593833986403673823.a, SequenceMachineLib.memo_apply]
          rw [hSn, hS3, hpern]
          push_cast
          ring
        rw [ha_rec, hb_rec, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
  rw [key n]
  simp [A047284]
