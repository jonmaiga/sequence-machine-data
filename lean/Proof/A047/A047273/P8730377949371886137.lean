import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[and(1, C(n, 2))]+n` -/
theorem A047273.P8730377949371886137.correct : A047273.P8730377949371886137.Spec := by
  have hchoose_succ : ∀ k : ℕ, Nat.choose (k + 1) 2 = Nat.choose k 2 + k := by
    intro k
    have h : Nat.choose (k + 1) 2 = Nat.choose k 1 + Nat.choose k 2 := Nat.choose_succ_succ k 1
    rw [Nat.choose_one_right] at h
    omega
  have hf_pair : ∀ m : ℕ, P8730377949371886137.f1 m + P8730377949371886137.f1 (m + 2) = 1 := by
    intro m
    have hc1 := hchoose_succ m
    have hc2 := hchoose_succ (m + 1)
    have hc : Nat.choose (m + 2) 2 = Nat.choose m 2 + (2 * m + 1) := by
      have e : m + 2 = m + 1 + 1 := by omega
      rw [e, hc2, hc1]
      ring
    have hf : ∀ j : ℕ, P8730377949371886137.f1 j = Nat.choose j 2 % 2 := by
      intro j
      simp [P8730377949371886137.f1]
    rw [hf m, hf (m + 2), hc]
    omega
  have hf0 : P8730377949371886137.f1 0 = 0 := by decide
  have hf1 : P8730377949371886137.f1 1 = 0 := by decide
  have hf2 : P8730377949371886137.f1 2 = 1 := by decide
  have hf3 : P8730377949371886137.f1 3 = 1 := by decide
  have haN : ∀ k : ℕ, P8730377949371886137.a k = (∑ j ∈ Finset.range (k + 1), P8730377949371886137.f1 j) + k := by
    intro k
    simp [P8730377949371886137.a]
  have haZ : ∀ k : ℕ, (P8730377949371886137.a k : ℤ) = ((∑ j ∈ Finset.range (k + 1), P8730377949371886137.f1 j : ℕ) : ℤ) + (k : ℤ) := by
    intro k
    rw [haN k]
    push_cast
    ring
  have hdiff : ∀ k : ℕ, (P8730377949371886137.a (k + 1) : ℤ) = (P8730377949371886137.a k : ℤ) + (P8730377949371886137.f1 (k + 1) : ℤ) + 1 := by
    intro k
    have hs : (∑ j ∈ Finset.range (k + 1 + 1), P8730377949371886137.f1 j) = (∑ j ∈ Finset.range (k + 1), P8730377949371886137.f1 j) + P8730377949371886137.f1 (k + 1) := by
      rw [Finset.sum_range_succ]
    rw [haZ (k + 1), haZ k, hs]
    push_cast
    ring
  have hBrec : ∀ n : ℕ, (P8730377949371886137.a (n + 1 + 1 + 1 + 1) : ℤ) = 2 * (P8730377949371886137.a (n + 1 + 1 + 1) : ℤ) - 2 * (P8730377949371886137.a (n + 1 + 1) : ℤ) + 2 * (P8730377949371886137.a (n + 1) : ℤ) - (P8730377949371886137.a n : ℤ) := by
    intro n
    have d0 := hdiff n
    have d1 := hdiff (n + 1)
    have d2 := hdiff (n + 1 + 1)
    have d3 := hdiff (n + 1 + 1 + 1)
    have hp1 : P8730377949371886137.f1 (n + 1) + P8730377949371886137.f1 (n + 1 + 1 + 1) = 1 := by
      have h := hf_pair (n + 1)
      rwa [show n + 1 + 2 = n + 1 + 1 + 1 by omega] at h
    have hp2 : P8730377949371886137.f1 (n + 1 + 1) + P8730377949371886137.f1 (n + 1 + 1 + 1 + 1) = 1 := by
      have h := hf_pair (n + 1 + 1)
      rwa [show n + 1 + 1 + 2 = n + 1 + 1 + 1 + 1 by omega] at h
    have hp1Z : (P8730377949371886137.f1 (n + 1) : ℤ) + (P8730377949371886137.f1 (n + 1 + 1 + 1) : ℤ) = 1 := by exact_mod_cast hp1
    have hp2Z : (P8730377949371886137.f1 (n + 1 + 1) : ℤ) + (P8730377949371886137.f1 (n + 1 + 1 + 1 + 1) : ℤ) = 1 := by exact_mod_cast hp2
    omega
  have hb0 : P5050912492785340480.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 5] : List ℤ) (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4)) (show (0 : ℕ) < ([0, 1, 3, 5] : List ℤ).length by decide)
    simpa [P5050912492785340480.a] using h
  have hb1 : P5050912492785340480.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 5] : List ℤ) (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4)) (show (1 : ℕ) < ([0, 1, 3, 5] : List ℤ).length by decide)
    simpa [P5050912492785340480.a] using h
  have hb2 : P5050912492785340480.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 5] : List ℤ) (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4)) (show (2 : ℕ) < ([0, 1, 3, 5] : List ℤ).length by decide)
    simpa [P5050912492785340480.a] using h
  have hb3 : P5050912492785340480.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 5] : List ℤ) (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4)) (show (3 : ℕ) < ([0, 1, 3, 5] : List ℤ).length by decide)
    simpa [P5050912492785340480.a] using h
  have hbrec : ∀ n : ℕ, P5050912492785340480.a (n + 1 + 1 + 1 + 1) = 2 * P5050912492785340480.a (n + 1 + 1 + 1) - 2 * P5050912492785340480.a (n + 1 + 1) + 2 * P5050912492785340480.a (n + 1) - P5050912492785340480.a n := by
    intro n
    have hlen : ([0, 1, 3, 5] : List ℤ).length ≤ n + 1 + 1 + 1 + 1 := by
      have hl : ([0, 1, 3, 5] : List ℤ).length = 4 := rfl
      omega
    have h := SequenceMachineLib.rec_of_le ([0, 1, 3, 5] : List ℤ) (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4)) hlen
    simp only [P5050912492785340480.a]
    rw [h]
    simp [show n + 1 + 1 + 1 + 1 - 1 = n + 1 + 1 + 1 by omega, show n + 1 + 1 + 1 + 1 - 2 = n + 1 + 1 by omega, show n + 1 + 1 + 1 + 1 - 3 = n + 1 by omega, show n + 1 + 1 + 1 + 1 - 4 = n by omega, show n + 1 + 1 + 1 < n + 1 + 1 + 1 + 1 by omega, show n + 1 + 1 < n + 1 + 1 + 1 + 1 by omega, show n + 1 < n + 1 + 1 + 1 + 1 by omega, show n < n + 1 + 1 + 1 + 1 by omega]
  have hpack : ∀ n : ℕ, (P8730377949371886137.a n : ℤ) = P5050912492785340480.a n ∧ (P8730377949371886137.a (n + 1) : ℤ) = P5050912492785340480.a (n + 1) ∧ (P8730377949371886137.a (n + 1 + 1) : ℤ) = P5050912492785340480.a (n + 1 + 1) ∧ (P8730377949371886137.a (n + 1 + 1 + 1) : ℤ) = P5050912492785340480.a (n + 1 + 1 + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · show (P8730377949371886137.a 0 : ℤ) = P5050912492785340480.a 0
        rw [hb0]
        simp [P8730377949371886137.a, hf0]
      · show (P8730377949371886137.a 1 : ℤ) = P5050912492785340480.a 1
        rw [hb1, haZ 1]
        have hs : (∑ j ∈ Finset.range (1 + 1), P8730377949371886137.f1 j) = 0 := by
          show (∑ j ∈ Finset.range (0 + 1 + 1), P8730377949371886137.f1 j) = 0
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          simp [hf0, hf1]
        rw [hs]
        norm_num
      · show (P8730377949371886137.a 2 : ℤ) = P5050912492785340480.a 2
        rw [hb2, haZ 2]
        have hs : (∑ j ∈ Finset.range (2 + 1), P8730377949371886137.f1 j) = 1 := by
          show (∑ j ∈ Finset.range (0 + 1 + 1 + 1), P8730377949371886137.f1 j) = 1
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
          simp [hf0, hf1, hf2]
        rw [hs]
        norm_num
      · show (P8730377949371886137.a 3 : ℤ) = P5050912492785340480.a 3
        rw [hb3, haZ 3]
        have hs : (∑ j ∈ Finset.range (3 + 1), P8730377949371886137.f1 j) = 2 := by
          show (∑ j ∈ Finset.range (0 + 1 + 1 + 1 + 1), P8730377949371886137.f1 j) = 2
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
          simp [hf0, hf1, hf2, hf3]
        rw [hs]
        norm_num
    | succ n ih =>
      obtain ⟨h0, h1, h2, h3⟩ := ih
      refine ⟨h1, h2, h3, ?_⟩
      rw [hBrec n, hbrec n, h0, h1, h2, h3]
  intro n
  have hn := (hpack n).1
  have hA : A047273 (n + 1) = P5050912492785340480.a n := by simp [A047273]
  rw [hA]
  exact hn
