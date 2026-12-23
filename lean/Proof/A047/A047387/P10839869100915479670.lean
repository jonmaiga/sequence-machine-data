import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[or(1, a(n-3))]` with `a(0)=1, a(1)=1, a(2)=3, a(3)=3` -/
theorem A047387.P10839869100915479670.correct : A047387.P10839869100915479670.Spec := by
  have hF0 : P10839869100915479670.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 3, 3] : List ℕ) (fun n f1 => Nat.lor 1 (f1 (n - 3))) (n := 0) (by decide)
    simpa [P10839869100915479670.f1] using h
  have hF1 : P10839869100915479670.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 3, 3] : List ℕ) (fun n f1 => Nat.lor 1 (f1 (n - 3))) (n := 1) (by decide)
    simpa [P10839869100915479670.f1] using h
  have hF2 : P10839869100915479670.f1 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 3, 3] : List ℕ) (fun n f1 => Nat.lor 1 (f1 (n - 3))) (n := 2) (by decide)
    simpa [P10839869100915479670.f1] using h
  have hF3 : P10839869100915479670.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 1, 3, 3] : List ℕ) (fun n f1 => Nat.lor 1 (f1 (n - 3))) (n := 3) (by decide)
    simpa [P10839869100915479670.f1] using h
  have hB0 : P11567559832869142688.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [P11567559832869142688.a] using h
  have hB1 : P11567559832869142688.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [P11567559832869142688.a] using h
  have hB2 : P11567559832869142688.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [P11567559832869142688.a] using h
  have hB3 : P11567559832869142688.a 3 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [P11567559832869142688.a] using h
  have hFstep : ∀ n, 4 ≤ n → P10839869100915479670.f1 n = Nat.lor 1 (P10839869100915479670.f1 (n - 3)) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([1, 1, 3, 3] : List ℕ) (fun n f1 => Nat.lor 1 (f1 (n - 3))) (n := n) (by simpa using hn)
    simpa [P10839869100915479670.f1, show n - 3 < n by omega] using h
  have hBstep : ∀ n, 4 ≤ n → P11567559832869142688.a n = P11567559832869142688.a (n - 1) + P11567559832869142688.a (n - 3) - P11567559832869142688.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([1, 2, 5, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)
    simpa [P11567559832869142688.a, show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega] using h
  have hFchar : ∀ n, P10839869100915479670.f1 n = if n = 0 then 1 else if n % 3 = 1 then 1 else 3 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn4 : n < 4
      · interval_cases n <;> simp [hF0, hF1, hF2, hF3]
      · rw [hFstep n (by omega), ih (n - 3) (by omega)]
        rw [if_neg (show ¬(n - 3 = 0) by omega), if_neg (show ¬(n = 0) by omega), show (n - 3) % 3 = n % 3 by omega]
        split_ifs <;> decide
  have hBstep3 : ∀ m, P11567559832869142688.a (m + 3) = P11567559832869142688.a m + 7 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        simp [hB0, hB3]
      · have hrec := hBstep (m + 3) (by omega)
        rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 3 = m by omega, show m + 3 - 4 = m - 1 by omega] at hrec
        have ih' := ih (m - 1) (by omega)
        rw [show m - 1 + 3 = m + 2 by omega] at ih'
        omega
  have hAdef : ∀ m, P10839869100915479670.a m = ∑ j ∈ Finset.range (m + 1), P10839869100915479670.f1 j := by
    intro m
    simp [P10839869100915479670.a]
  have hsum3 : ∀ k, (∑ j ∈ Finset.range (k + 3), P10839869100915479670.f1 j) = (∑ j ∈ Finset.range k, P10839869100915479670.f1 j) + P10839869100915479670.f1 k + P10839869100915479670.f1 (k + 1) + P10839869100915479670.f1 (k + 2) := by
    intro k
    simp [Finset.sum_range_succ, add_assoc]
  have hmain : ∀ n, (P10839869100915479670.a n : ℤ) = P11567559832869142688.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn3 : n < 3
      · interval_cases n <;> simp [hAdef, Finset.sum_range_succ, hF0, hF1, hF2, hB0, hB1, hB2]
      · have hn3ge : 3 ≤ n := by omega
        have hsum7 : P10839869100915479670.f1 (n - 2) + P10839869100915479670.f1 (n - 1) + P10839869100915479670.f1 n = 7 := by
          have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
            have hlt := Nat.mod_lt n (show 0 < 3 by norm_num)
            omega
          rcases hm with hm | hm | hm <;> rw [hFchar (n - 2), hFchar (n - 1), hFchar n] <;> split_ifs <;> omega
        have hAstep : P10839869100915479670.a n = P10839869100915479670.a (n - 3) + 7 := by
          rw [hAdef n, hAdef (n - 3), show n + 1 = (n - 2) + 3 by omega, hsum3 (n - 2), show (n - 3) + 1 = n - 2 by omega, show (n - 2) + 1 = n - 1 by omega, show (n - 2) + 2 = n by omega]
          omega
        have hBstepN : P11567559832869142688.a n = P11567559832869142688.a (n - 3) + 7 := by
          have h := hBstep3 (n - 3)
          rwa [show (n - 3) + 3 = n by omega] at h
        have hcast : (P10839869100915479670.a n : ℤ) = (P10839869100915479670.a (n - 3) : ℤ) + 7 := by
          rw [hAstep]
          push_cast
          ring
        rw [hcast, ih (n - 3) (by omega), ← hBstepN]
  intro n
  simp [A047387, hmain n]
