import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(6, a(n-4))]` with `a(0)=1, a(1)=3, a(2)=1, a(3)=1, a(4)=2` -/
theorem A047313.P15044980297965848129.correct : A047313.P15044980297965848129.Spec := by
  intro n
  have hF0 : P15044980297965848129.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 1, 1, 2] : List ℕ)
      (fun n f1 => Nat.gcd 6 (f1 (n - 4)))
      (show (0 : ℕ) < ([1, 3, 1, 1, 2] : List ℕ).length by decide)
    simpa [P15044980297965848129.f1] using h
  have hF1 : P15044980297965848129.f1 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 1, 1, 2] : List ℕ)
      (fun n f1 => Nat.gcd 6 (f1 (n - 4)))
      (show (1 : ℕ) < ([1, 3, 1, 1, 2] : List ℕ).length by decide)
    simpa [P15044980297965848129.f1] using h
  have hF2 : P15044980297965848129.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 1, 1, 2] : List ℕ)
      (fun n f1 => Nat.gcd 6 (f1 (n - 4)))
      (show (2 : ℕ) < ([1, 3, 1, 1, 2] : List ℕ).length by decide)
    simpa [P15044980297965848129.f1] using h
  have hF3 : P15044980297965848129.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 1, 1, 2] : List ℕ)
      (fun n f1 => Nat.gcd 6 (f1 (n - 4)))
      (show (3 : ℕ) < ([1, 3, 1, 1, 2] : List ℕ).length by decide)
    simpa [P15044980297965848129.f1] using h
  have hF4 : P15044980297965848129.f1 4 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 1, 1, 2] : List ℕ)
      (fun n f1 => Nat.gcd 6 (f1 (n - 4)))
      (show (4 : ℕ) < ([1, 3, 1, 1, 2] : List ℕ).length by decide)
    simpa [P15044980297965848129.f1] using h
  have hB0 : P15827640588781624304.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show (0 : ℕ) < ([1, 4, 5, 6, 8] : List ℤ).length by decide)
    simpa [P15827640588781624304.a] using h
  have hB1 : P15827640588781624304.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show (1 : ℕ) < ([1, 4, 5, 6, 8] : List ℤ).length by decide)
    simpa [P15827640588781624304.a] using h
  have hB2 : P15827640588781624304.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show (2 : ℕ) < ([1, 4, 5, 6, 8] : List ℤ).length by decide)
    simpa [P15827640588781624304.a] using h
  have hB3 : P15827640588781624304.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show (3 : ℕ) < ([1, 4, 5, 6, 8] : List ℤ).length by decide)
    simpa [P15827640588781624304.a] using h
  have hB4 : P15827640588781624304.a 4 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show (4 : ℕ) < ([1, 4, 5, 6, 8] : List ℤ).length by decide)
    simpa [P15827640588781624304.a] using h
  have hFstep : ∀ n, 5 ≤ n → P15044980297965848129.f1 n =
      Nat.gcd 6 (P15044980297965848129.f1 (n - 4)) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([1, 3, 1, 1, 2] : List ℕ)
      (fun n f1 => Nat.gcd 6 (f1 (n - 4)))
      (show ([1, 3, 1, 1, 2] : List ℕ).length ≤ n by simpa using hn)
    have hlt : n - 4 < n := by omega
    simpa [hlt, P15044980297965848129.f1] using h
  have hBstep : ∀ n, 5 ≤ n → P15827640588781624304.a n =
      P15827640588781624304.a (n - 1) + P15827640588781624304.a (n - 4) -
        P15827640588781624304.a (n - 5) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([1, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show ([1, 4, 5, 6, 8] : List ℤ).length ≤ n by simpa using hn)
    have h1 : n - 1 < n := by omega
    have h2 : n - 4 < n := by omega
    have h3 : n - 5 < n := by omega
    simpa [h1, h2, h3, P15827640588781624304.a] using h
  have hFdvd : ∀ k, P15044980297965848129.f1 k ∣ 6 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 5
      · have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl
        · rw [hF0]; decide
        · rw [hF1]; decide
        · rw [hF2]; decide
        · rw [hF3]; decide
        · rw [hF4]; decide
      · have hk5 : 5 ≤ k := by omega
        rw [hFstep k hk5]
        exact Nat.gcd_dvd_left 6 _
  have hSstep : ∀ k, P15044980297965848129.a (k + 1) =
      P15044980297965848129.a k + P15044980297965848129.f1 (k + 1) := by
    intro k
    simp [P15044980297965848129.a, Finset.sum_range_succ]
  have hS0 : P15044980297965848129.a 0 = 1 := by
    simp [P15044980297965848129.a, hF0]
  have hS1 : P15044980297965848129.a 1 = 4 := by
    have h := hSstep 0
    simpa [hS0, hF1] using h
  have hS2 : P15044980297965848129.a 2 = 5 := by
    have h := hSstep 1
    simpa [hS1, hF2] using h
  have hS3 : P15044980297965848129.a 3 = 6 := by
    have h := hSstep 2
    simpa [hS2, hF3] using h
  have hS4 : P15044980297965848129.a 4 = 8 := by
    have h := hSstep 3
    simpa [hS3, hF4] using h
  have hmain : ∀ n, (P15044980297965848129.a n : ℤ) =
      P15827640588781624304.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn5 : 5 ≤ n
      · have ih1 := ih (n - 1) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have ih5 := ih (n - 5) (by omega)
        have hB := hBstep n hn5
        have hFn : P15044980297965848129.f1 n =
            P15044980297965848129.f1 (n - 4) := by
          rw [hFstep n hn5]
          apply Nat.dvd_antisymm
          · exact Nat.gcd_dvd_right _ _
          · exact Nat.dvd_gcd (hFdvd (n - 4)) (dvd_refl _)
        have hSn_nat : P15044980297965848129.a n =
            P15044980297965848129.a (n - 1) + P15044980297965848129.f1 n := by
          have h := hSstep (n - 1)
          rwa [show n - 1 + 1 = n by omega] at h
        have hSdiff_nat : P15044980297965848129.a (n - 4) =
            P15044980297965848129.a (n - 5) + P15044980297965848129.f1 (n - 4) := by
          have h := hSstep (n - 5)
          rwa [show n - 5 + 1 = n - 4 by omega] at h
        have hSn : (P15044980297965848129.a n : ℤ) =
            (P15044980297965848129.a (n - 1) : ℤ) +
              (P15044980297965848129.f1 n : ℤ) := by
          exact_mod_cast hSn_nat
        have hSdiff : (P15044980297965848129.a (n - 4) : ℤ) =
            (P15044980297965848129.a (n - 5) : ℤ) +
              (P15044980297965848129.f1 (n - 4) : ℤ) := by
          exact_mod_cast hSdiff_nat
        have hFn_int : (P15044980297965848129.f1 n : ℤ) =
            (P15044980297965848129.f1 (n - 4) : ℤ) := by
          exact_mod_cast hFn
        omega
      · have hnlt : n < 5 := by omega
        have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl
        · simp [hS0, hB0]
        · simp [hS1, hB1]
        · simp [hS2, hB2]
        · simp [hS3, hB3]
        · simp [hS4, hB4]
  simpa [A047313] using hmain n
