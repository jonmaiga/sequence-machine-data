import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[ceil(2^((n-1)%3))]` -/
theorem A047350.P4982908329667071151.correct : A047350.P4982908329667071151.Spec := by
  intro n
  have hf1 : ∀ j : ℕ, P4982908329667071151.f1 j =
      ⌈(2 : ℚ) ^ (Int.tmod ((j : ℤ) - 1) 3 : ℤ)⌉ := by
    intro j
    simp [P4982908329667071151.f1]
  have htmod_nat : ∀ m : ℕ, Int.tmod (m : ℤ) 3 = ((m % 3 : ℕ) : ℤ) := by
    intro m
    first
      | exact (Int.ofNat_tmod m 3).symm
      | exact Int.ofNat_tmod m 3
  have hv0 : P4982908329667071151.f1 0 = 1 := by
    have e0 : Int.tmod (((0 : ℕ) : ℤ) - 1) 3 = -1 := by decide
    rw [hf1 0, e0]
    norm_num
  have hv1 : P4982908329667071151.f1 1 = 1 := by
    have e1 : Int.tmod (((1 : ℕ) : ℤ) - 1) 3 = 0 := by decide
    rw [hf1 1, e1]
    norm_num
  have hv2 : P4982908329667071151.f1 2 = 2 := by
    have e2 : Int.tmod (((2 : ℕ) : ℤ) - 1) 3 = 1 := by decide
    rw [hf1 2, e2]
    norm_num
  have htriple : ∀ t : ℕ, P4982908329667071151.f1 (t + 1) +
      P4982908329667071151.f1 (t + 2) + P4982908329667071151.f1 (t + 3) = 7 := by
    intro t
    have hcases : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    have e1 : Int.tmod (((t + 1 : ℕ) : ℤ) - 1) 3 = ((t % 3 : ℕ) : ℤ) := by
      have hc : (((t + 1 : ℕ) : ℤ) - 1) = (t : ℤ) := by omega
      rw [hc, htmod_nat]
    have e2 : Int.tmod (((t + 2 : ℕ) : ℤ) - 1) 3 = (((t + 1) % 3 : ℕ) : ℤ) := by
      have hc : (((t + 2 : ℕ) : ℤ) - 1) = ((t + 1 : ℕ) : ℤ) := by omega
      rw [hc, htmod_nat]
    have e3 : Int.tmod (((t + 3 : ℕ) : ℤ) - 1) 3 = (((t + 2) % 3 : ℕ) : ℤ) := by
      have hc : (((t + 3 : ℕ) : ℤ) - 1) = ((t + 2 : ℕ) : ℤ) := by omega
      rw [hc, htmod_nat]
    rw [hf1 (t + 1), hf1 (t + 2), hf1 (t + 3), e1, e2, e3]
    rcases hcases with h | h | h
    · have h2 : (t + 1) % 3 = 1 := by omega
      have h3 : (t + 2) % 3 = 2 := by omega
      rw [h, h2, h3]
      norm_num
    · have h2 : (t + 1) % 3 = 2 := by omega
      have h3 : (t + 2) % 3 = 0 := by omega
      rw [h, h2, h3]
      norm_num
    · have h2 : (t + 1) % 3 = 0 := by omega
      have h3 : (t + 2) % 3 = 1 := by omega
      rw [h, h2, h3]
      norm_num
  have hsum3 : ∀ m : ℕ, (∑ j ∈ Finset.range (m + 3 + 1), P4982908329667071151.f1 j) =
      (∑ j ∈ Finset.range (m + 1), P4982908329667071151.f1 j) +
        (P4982908329667071151.f1 (m + 1) + P4982908329667071151.f1 (m + 2) +
          P4982908329667071151.f1 (m + 3)) := by
    intro m
    rw [Finset.sum_range_succ, show m + 3 = m + 2 + 1 by omega, Finset.sum_range_succ,
      show m + 2 = m + 1 + 1 by omega, Finset.sum_range_succ]
    ring
  have hb0 : A047350.P10128043703620444739.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1, 2, 4] (fun n a => a (n - 3) + 7) (n := 0) (by simp)
    simpa [A047350.P10128043703620444739.a] using h
  have hb1 : A047350.P10128043703620444739.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [1, 2, 4] (fun n a => a (n - 3) + 7) (n := 1) (by simp)
    simpa [A047350.P10128043703620444739.a] using h
  have hb2 : A047350.P10128043703620444739.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [1, 2, 4] (fun n a => a (n - 3) + 7) (n := 2) (by simp)
    simpa [A047350.P10128043703620444739.a] using h
  have hbrec : ∀ n : ℕ, 3 ≤ n →
      A047350.P10128043703620444739.a n =
        A047350.P10128043703620444739.a (n - 3) + 7 := by
    intro n hn
    have hle : ([1, 2, 4] : List ℕ).length ≤ n := by simp; omega
    have hlt : n - 3 < n := by omega
    have h := SequenceMachineLib.rec_of_le ([1, 2, 4] : List ℕ) (fun n a => a (n - 3) + 7) hle
    show SequenceMachineLib.rec [1, 2, 4] (fun n a => a (n - 3) + 7) n =
      SequenceMachineLib.rec [1, 2, 4] (fun n a => a (n - 3) + 7) (n - 3) + 7
    rw [h]
    simp [hlt]
  have hmain : ∀ n : ℕ, P4982908329667071151.a n =
      ((A047350.P10128043703620444739.a n : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 3
      · interval_cases n
        · simp [P4982908329667071151.a, Finset.sum_range_succ, hv0, hb0]
        · simp [P4982908329667071151.a, Finset.sum_range_succ, hv0, hv1, hb1]
        · simp [P4982908329667071151.a, Finset.sum_range_succ, hv0, hv1, hv2, hb2]
      · obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = t + 3 := ⟨n - 3, by omega⟩
        have iht := ih t (by omega)
        have hb := hbrec (t + 3) (by omega)
        rw [show t + 3 - 3 = t by omega] at hb
        have hsum := hsum3 t
        have ha : P4982908329667071151.a (t + 3) =
            ∑ j ∈ Finset.range (t + 3 + 1), P4982908329667071151.f1 j := by
          simp [P4982908329667071151.a]
        have hat : P4982908329667071151.a t =
            ∑ j ∈ Finset.range (t + 1), P4982908329667071151.f1 j := by
          simp [P4982908329667071151.a]
        rw [ha, hsum, ← hat, htriple t, iht, hb]
        simp
  rw [hmain n]
  have hsub : n + 1 - 1 = n := by omega
  simp [A047350, hsub]
