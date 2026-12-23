import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(2, ∑[n])]-1` -/
theorem A047255.P3737730025234990620.correct : A047255.P3737730025234990620.Spec := by
  intro n
  have hgcd : ∀ x : ℕ, Nat.gcd 2 x = if x % 2 = 0 then 2 else 1 := by
    intro x
    have hlt : x % 2 < 2 := Nat.mod_lt x (by norm_num)
    by_cases hx : x % 2 = 0
    · rw [Nat.gcd_rec]
      simp [hx]
    · have hx1 : x % 2 = 1 := by omega
      rw [Nat.gcd_rec]
      simp [hx1]
  have hf2 : ∀ j : ℕ, P3737730025234990620.f2 j = j := by
    intro j
    simp [P3737730025234990620.f2]
  have hf1_eq : ∀ n : ℕ, P3737730025234990620.f1 n =
      Nat.gcd 2 (∑ j ∈ Finset.range (n + 1), j) := by
    intro n
    simp [P3737730025234990620.f1, hf2]
  have hperiod : ∀ n : ℕ, P3737730025234990620.f1 (n + 4) =
      P3737730025234990620.f1 n := by
    intro n
    rw [hf1_eq (n + 4), hf1_eq n]
    have hsum : (∑ j ∈ Finset.range (n + 4 + 1), j) =
        (∑ j ∈ Finset.range (n + 1), j) + (4 * n + 10) := by
      simp only [Finset.sum_range_succ]
      ring
    rw [hsum, hgcd, hgcd]
    have hmod : ((∑ j ∈ Finset.range (n + 1), j) + (4 * n + 10)) % 2 =
        (∑ j ∈ Finset.range (n + 1), j) % 2 := by omega
    rw [hmod]
  have hb0 : P3737730025234990620.f1 0 = 2 := by
    simp [P3737730025234990620.f1, P3737730025234990620.f2, Finset.sum_range_succ]
  have hb1 : P3737730025234990620.f1 1 = 1 := by
    simp [P3737730025234990620.f1, P3737730025234990620.f2, Finset.sum_range_succ]
  have hb2 : P3737730025234990620.f1 2 = 1 := by
    simp [P3737730025234990620.f1, P3737730025234990620.f2, Finset.sum_range_succ]
  have hb3 : P3737730025234990620.f1 3 = 2 := by
    simp [P3737730025234990620.f1, P3737730025234990620.f2, Finset.sum_range_succ]
  have hfour : ∀ m : ℕ, P3737730025234990620.f1 m + P3737730025234990620.f1 (m + 1) +
      P3737730025234990620.f1 (m + 2) + P3737730025234990620.f1 (m + 3) = 6 := by
    intro m
    induction m with
    | zero =>
      show P3737730025234990620.f1 0 + P3737730025234990620.f1 1 +
        P3737730025234990620.f1 2 + P3737730025234990620.f1 3 = 6
      rw [hb0, hb1, hb2, hb3]
    | succ m ih =>
      show P3737730025234990620.f1 (m + 1) + P3737730025234990620.f1 (m + 2) +
        P3737730025234990620.f1 (m + 3) + P3737730025234990620.f1 (m + 4) = 6
      rw [hperiod m]
      omega
  have hsum4 : ∀ m : ℕ, (∑ j ∈ Finset.range (m + 4 + 1), P3737730025234990620.f1 j) =
      (∑ j ∈ Finset.range (m + 1), P3737730025234990620.f1 j) + 6 := by
    intro m
    have hexpand : (∑ j ∈ Finset.range (m + 4 + 1), P3737730025234990620.f1 j) =
        (∑ j ∈ Finset.range (m + 1), P3737730025234990620.f1 j) +
        (P3737730025234990620.f1 (m + 1) + P3737730025234990620.f1 (m + 2) +
        P3737730025234990620.f1 (m + 3) + P3737730025234990620.f1 (m + 4)) := by
      simp only [Finset.sum_range_succ]
      ring
    rw [hexpand, hperiod m]
    have h4 := hfour m
    omega
  have ha_eq : ∀ n : ℕ, P3737730025234990620.a n =
      (((∑ j ∈ Finset.range (n + 1), P3737730025234990620.f1 j) : ℕ) : ℤ) - 1 := by
    intro n
    simp [P3737730025234990620.a]
  have hRHS : ∀ n : ℕ, A047255 (n + 1) =
      (P1071511240433996966.a n : ℤ) := by
    intro n
    simp [A047255]
  have hB0 : P1071511240433996966.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (seeds := ([1, 2, 3, 5] : List ℕ))
      (step := fun n a => a (n - 4) + 6) (n := 0) (by decide)
    simpa [P1071511240433996966.a] using h
  have hB1 : P1071511240433996966.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (seeds := ([1, 2, 3, 5] : List ℕ))
      (step := fun n a => a (n - 4) + 6) (n := 1) (by decide)
    simpa [P1071511240433996966.a] using h
  have hB2 : P1071511240433996966.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (seeds := ([1, 2, 3, 5] : List ℕ))
      (step := fun n a => a (n - 4) + 6) (n := 2) (by decide)
    simpa [P1071511240433996966.a] using h
  have hB3 : P1071511240433996966.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (seeds := ([1, 2, 3, 5] : List ℕ))
      (step := fun n a => a (n - 4) + 6) (n := 3) (by decide)
    simpa [P1071511240433996966.a] using h
  have hBstep : ∀ n : ℕ, 4 ≤ n → P1071511240433996966.a n =
      P1071511240433996966.a (n - 4) + 6 := by
    intro n hn
    have hlen : ([1, 2, 3, 5] : List ℕ).length ≤ n := by simpa using hn
    have h := SequenceMachineLib.rec_of_le ([1, 2, 3, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) hlen
    have hlt : n - 4 < n := by omega
    simp only [P1071511240433996966.a]
    rw [h]
    simp [hlt]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 4 ≤ n
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have hih : P3737730025234990620.a m = (P1071511240433996966.a m : ℤ) := by
        have h1 := ih m (by omega)
        rwa [hRHS m] at h1
      rw [ha_eq m] at hih
      have hBstepm : P1071511240433996966.a (m + 4) =
          P1071511240433996966.a m + 6 := by
        simpa using hBstep (m + 4) (by omega)
      rw [hRHS (m + 4), ha_eq (m + 4), hsum4 m, hBstepm]
      push_cast at hih
      push_cast
      omega
    · have hnlt : n < 4 := by omega
      interval_cases n <;> norm_num [ha_eq, hRHS, hb0, hb1, hb2, hb3, hB0, hB1, hB2, hB3,
        Finset.sum_range_succ]
