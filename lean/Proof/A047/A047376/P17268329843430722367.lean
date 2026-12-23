import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[or(1, a(n-3))]` with `a(0)=1, a(1)=3, a(2)=1, a(3)=3` -/
theorem A047376.P17268329843430722367.correct : A047376.P17268329843430722367.Spec := by
  have hF0 : P17268329843430722367.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1, 3, 1, 3] (fun n f1 => Nat.lor 1 (f1 (n - 3))) (n := 0) (by decide)
    simpa [P17268329843430722367.f1] using h
  have hF1 : P17268329843430722367.f1 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [1, 3, 1, 3] (fun n f1 => Nat.lor 1 (f1 (n - 3))) (n := 1) (by decide)
    simpa [P17268329843430722367.f1] using h
  have hF2 : P17268329843430722367.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1, 3, 1, 3] (fun n f1 => Nat.lor 1 (f1 (n - 3))) (n := 2) (by decide)
    simpa [P17268329843430722367.f1] using h
  have hF3 : P17268329843430722367.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [1, 3, 1, 3] (fun n f1 => Nat.lor 1 (f1 (n - 3))) (n := 3) (by decide)
    simpa [P17268329843430722367.f1] using h
  have hB0 : P16363263419380333710.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 8] : List ℤ) (fun n (a : ℕ → ℤ) => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [P16363263419380333710.a] using h
  have hB1 : P16363263419380333710.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 8] : List ℤ) (fun n (a : ℕ → ℤ) => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [P16363263419380333710.a] using h
  have hB2 : P16363263419380333710.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 8] : List ℤ) (fun n (a : ℕ → ℤ) => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [P16363263419380333710.a] using h
  have hB3 : P16363263419380333710.a 3 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4, 5, 8] : List ℤ) (fun n (a : ℕ → ℤ) => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [P16363263419380333710.a] using h
  have hFstep : ∀ n, 4 ≤ n → P17268329843430722367.f1 n = Nat.lor 1 (P17268329843430722367.f1 (n - 3)) := by
    intro n hn
    have hlt : n - 3 < n := by omega
    have h := SequenceMachineLib.rec_of_le [1, 3, 1, 3] (fun n f1 => Nat.lor 1 (f1 (n - 3))) (n := n) (by simpa using hn)
    simpa [P17268329843430722367.f1, hlt] using h
  have hBrec : ∀ n, 4 ≤ n → P16363263419380333710.a n = P16363263419380333710.a (n - 1) + P16363263419380333710.a (n - 3) - P16363263419380333710.a (n - 4) := by
    intro n hn
    have h1 : n - 1 < n := by omega
    have h3 : n - 3 < n := by omega
    have h4 : n - 4 < n := by omega
    have h := SequenceMachineLib.rec_of_le ([1, 4, 5, 8] : List ℤ) (fun n (a : ℕ → ℤ) => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)
    simpa [P16363263419380333710.a, h1, h3, h4] using h
  have hBstep3 : ∀ m, P16363263419380333710.a (m + 3) = P16363263419380333710.a m + 7 := by
    intro m
    induction m with
    | zero =>
      show P16363263419380333710.a 3 = P16363263419380333710.a 0 + 7
      norm_num [hB3, hB0]
    | succ m ih =>
      show P16363263419380333710.a (m + 4) = P16363263419380333710.a (m + 1) + 7
      have hrec := hBrec (m + 4) (by omega)
      rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega] at hrec
      rw [hrec, ih]
      ring
  have hFchar : ∀ n, P17268329843430722367.f1 n = if n = 0 then 1 else if n % 3 = 2 then 1 else 3 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn4 : n < 4
      · interval_cases n <;> simp [hF0, hF1, hF2, hF3]
      · rw [hFstep n (by omega), ih (n - 3) (by omega)]
        rw [if_neg (show ¬(n - 3 = 0) by omega), if_neg (show ¬(n = 0) by omega), show (n - 3) % 3 = n % 3 by omega]
        split_ifs <;> decide
  have hAdef : ∀ m, P17268329843430722367.a m = ∑ j ∈ Finset.range (m + 1), P17268329843430722367.f1 j := by
    intro m
    simp [P17268329843430722367.a]
  have hsum3 : ∀ k, (∑ j ∈ Finset.range (k + 3), P17268329843430722367.f1 j) = (∑ j ∈ Finset.range k, P17268329843430722367.f1 j) + P17268329843430722367.f1 k + P17268329843430722367.f1 (k + 1) + P17268329843430722367.f1 (k + 2) := by
    intro k
    simp [Finset.sum_range_succ, add_assoc]
  have hmain : ∀ n, (P17268329843430722367.a n : ℤ) = P16363263419380333710.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn3 : n < 3
      · interval_cases n <;> simp [hAdef, Finset.sum_range_succ, hF0, hF1, hF2, hB0, hB1, hB2]
      · have hn3ge : 3 ≤ n := by omega
        have hsum7 : P17268329843430722367.f1 (n - 2) + P17268329843430722367.f1 (n - 1) + P17268329843430722367.f1 n = 7 := by
          have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
            have hlt := Nat.mod_lt n (show 0 < 3 by norm_num)
            omega
          rcases hm with hm | hm | hm <;> rw [hFchar (n - 2), hFchar (n - 1), hFchar n] <;> split_ifs <;> omega
        have hAstep : P17268329843430722367.a n = P17268329843430722367.a (n - 3) + 7 := by
          rw [hAdef n, hAdef (n - 3), show n + 1 = (n - 2) + 3 by omega, hsum3 (n - 2), show (n - 3) + 1 = n - 2 by omega, show (n - 2) + 1 = n - 1 by omega, show (n - 2) + 2 = n by omega]
          omega
        have hBstep : P16363263419380333710.a n = P16363263419380333710.a (n - 3) + 7 := by
          have h := hBstep3 (n - 3)
          rwa [show (n - 3) + 3 = n by omega] at h
        have hcast : (P17268329843430722367.a n : ℤ) = (P17268329843430722367.a (n - 3) : ℤ) + 7 := by
          rw [hAstep]
          push_cast
          ring
        rw [hcast, ih (n - 3) (by omega), ← hBstep]
  intro n
  simp [A047376, hmain n]
