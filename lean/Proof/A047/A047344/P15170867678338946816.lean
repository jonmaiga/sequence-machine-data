import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-4)^a(n-1)]` with `a(0)=0, a(1)=1, a(2)=2, a(3)=1, a(4)=3` -/
theorem A047344.P15170867678338946816.correct : A047344.P15170867678338946816.Spec := by
  have hF0 : P15170867678338946816.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 2, 1, 3] (fun n f1 => f1 (n - 4) ^ f1 (n - 1)) (n := 0) (by simp)
    simpa [P15170867678338946816.f1] using h
  have hF1 : P15170867678338946816.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 2, 1, 3] (fun n f1 => f1 (n - 4) ^ f1 (n - 1)) (n := 1) (by simp)
    simpa [P15170867678338946816.f1] using h
  have hF2 : P15170867678338946816.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 2, 1, 3] (fun n f1 => f1 (n - 4) ^ f1 (n - 1)) (n := 2) (by simp)
    simpa [P15170867678338946816.f1] using h
  have hF3 : P15170867678338946816.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 2, 1, 3] (fun n f1 => f1 (n - 4) ^ f1 (n - 1)) (n := 3) (by simp)
    simpa [P15170867678338946816.f1] using h
  have hF4 : P15170867678338946816.f1 4 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 2, 1, 3] (fun n f1 => f1 (n - 4) ^ f1 (n - 1)) (n := 4) (by simp)
    simpa [P15170867678338946816.f1] using h
  have hB0 : P8669376299546858076.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 3, 4, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 0) (by simp)
    simpa [P8669376299546858076.a] using h
  have hB1 : P8669376299546858076.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 3, 4, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 1) (by simp)
    simpa [P8669376299546858076.a] using h
  have hB2 : P8669376299546858076.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 3, 4, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 2) (by simp)
    simpa [P8669376299546858076.a] using h
  have hB3 : P8669376299546858076.a 3 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 3, 4, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 3) (by simp)
    simpa [P8669376299546858076.a] using h
  have hB4 : P8669376299546858076.a 4 = 7 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 3, 4, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := 4) (by simp)
    simpa [P8669376299546858076.a] using h
  have hFrec : ∀ n : ℕ, 5 ≤ n → P15170867678338946816.f1 n = P15170867678338946816.f1 (n - 4) ^ P15170867678338946816.f1 (n - 1) := by
    intro n hn
    have hlen : ([0, 1, 2, 1, 3] : List ℕ).length ≤ n := hn
    have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 1, 2, 1, 3] (fun n f1 => f1 (n - 4) ^ f1 (n - 1)) (n := n) hlen
    have h1 : n - 4 < n := by omega
    have h2 : n - 1 < n := by omega
    simpa [P15170867678338946816.f1, h1, h2] using h
  have hBrec : ∀ n : ℕ, 5 ≤ n → P8669376299546858076.a n = P8669376299546858076.a (n - 1) + P8669376299546858076.a (n - 4) - P8669376299546858076.a (n - 5) := by
    intro n hn
    have hlen : ([0, 1, 3, 4, 7] : List ℤ).length ≤ n := hn
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [0, 1, 3, 4, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) hlen
    have h1 : n - 1 < n := by omega
    have h2 : n - 4 < n := by omega
    have h3 : n - 5 < n := by omega
    simpa [P8669376299546858076.a, h1, h2, h3] using h
  have hconj : ∀ k : ℕ, P15170867678338946816.f1 (4 * k + 1) = 1 ∧ P15170867678338946816.f1 (4 * k + 2) = 2 ∧ P15170867678338946816.f1 (4 * k + 3) = 1 ∧ P15170867678338946816.f1 (4 * k + 4) = 3 := by
    intro k
    induction k with
    | zero => exact ⟨hF1, hF2, hF3, hF4⟩
    | succ k ih =>
      obtain ⟨ih1, ih2, ih3, ih4⟩ := ih
      have h1 : P15170867678338946816.f1 (4 * (k + 1) + 1) = 1 := by
        have e1 : 4 * (k + 1) + 1 - 4 = 4 * k + 1 := by omega
        have e2 : 4 * (k + 1) + 1 - 1 = 4 * k + 4 := by omega
        norm_num [hFrec (4 * (k + 1) + 1) (by omega), e1, e2, ih1, ih4]
      have h2 : P15170867678338946816.f1 (4 * (k + 1) + 2) = 2 := by
        have e1 : 4 * (k + 1) + 2 - 4 = 4 * k + 2 := by omega
        have e2 : 4 * (k + 1) + 2 - 1 = 4 * (k + 1) + 1 := by omega
        norm_num [hFrec (4 * (k + 1) + 2) (by omega), e1, e2, ih2, h1]
      have h3 : P15170867678338946816.f1 (4 * (k + 1) + 3) = 1 := by
        have e1 : 4 * (k + 1) + 3 - 4 = 4 * k + 3 := by omega
        have e2 : 4 * (k + 1) + 3 - 1 = 4 * (k + 1) + 2 := by omega
        norm_num [hFrec (4 * (k + 1) + 3) (by omega), e1, e2, ih3, h2]
      have h4 : P15170867678338946816.f1 (4 * (k + 1) + 4) = 3 := by
        have e1 : 4 * (k + 1) + 4 - 4 = 4 * k + 4 := by omega
        have e2 : 4 * (k + 1) + 4 - 1 = 4 * (k + 1) + 3 := by omega
        norm_num [hFrec (4 * (k + 1) + 4) (by omega), e1, e2, ih4, h3]
      exact ⟨h1, h2, h3, h4⟩
  have hper : ∀ m : ℕ, 1 ≤ m → P15170867678338946816.f1 (m + 4) = P15170867678338946816.f1 m := by
    intro m hm
    have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by
      have hlt := Nat.mod_lt m (show 0 < 4 by norm_num)
      omega
    rcases hmod with h | h | h | h
    · obtain ⟨k, hk⟩ : ∃ k, m = 4 * k + 4 := ⟨m / 4 - 1, by omega⟩
      rw [hk, show 4 * k + 4 + 4 = 4 * (k + 1) + 4 by ring, (hconj (k + 1)).2.2.2, (hconj k).2.2.2]
    · obtain ⟨k, hk⟩ : ∃ k, m = 4 * k + 1 := ⟨m / 4, by omega⟩
      rw [hk, show 4 * k + 1 + 4 = 4 * (k + 1) + 1 by ring, (hconj (k + 1)).1, (hconj k).1]
    · obtain ⟨k, hk⟩ : ∃ k, m = 4 * k + 2 := ⟨m / 4, by omega⟩
      rw [hk, show 4 * k + 2 + 4 = 4 * (k + 1) + 2 by ring, (hconj (k + 1)).2.1, (hconj k).2.1]
    · obtain ⟨k, hk⟩ : ∃ k, m = 4 * k + 3 := ⟨m / 4, by omega⟩
      rw [hk, show 4 * k + 3 + 4 = 4 * (k + 1) + 3 by ring, (hconj (k + 1)).2.2.1, (hconj k).2.2.1]
  have hFper : ∀ n : ℕ, 5 ≤ n → P15170867678338946816.f1 n = P15170867678338946816.f1 (n - 4) := by
    intro n hn
    have h := hper (n - 4) (by omega)
    rwa [show n - 4 + 4 = n by omega] at h
  have hmain : ∀ n : ℕ, P8669376299546858076.a n = ∑ j ∈ Finset.range (n + 1), (P15170867678338946816.f1 j : ℤ) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n IH
    by_cases hn5 : 5 ≤ n
    · have hs1 : (∑ j ∈ Finset.range (n + 1), (P15170867678338946816.f1 j : ℤ)) = (∑ j ∈ Finset.range ((n - 1) + 1), (P15170867678338946816.f1 j : ℤ)) + (P15170867678338946816.f1 n : ℤ) := by
        have e : n - 1 + 1 = n := by omega
        rw [e]
        exact Finset.sum_range_succ _ _
      have hs2 : (∑ j ∈ Finset.range ((n - 4) + 1), (P15170867678338946816.f1 j : ℤ)) = (∑ j ∈ Finset.range ((n - 5) + 1), (P15170867678338946816.f1 j : ℤ)) + (P15170867678338946816.f1 (n - 4) : ℤ) := by
        have e : n - 4 = (n - 5) + 1 := by omega
        rw [e]
        exact Finset.sum_range_succ _ _
      rw [hBrec n hn5, IH (n - 1) (by omega), IH (n - 4) (by omega), IH (n - 5) (by omega), hs1, hs2, hFper n hn5]
      ring
    · have hn4 : n < 5 := by omega
      interval_cases n <;> simp [Finset.sum_range_succ, hF0, hF1, hF2, hF3, hF4, hB0, hB1, hB2, hB3, hB4]
  intro n
  simp only [P15170867678338946816.a, A047344, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  push_cast
  exact (hmain n).symm
