import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[or(2, a(n-3))]` with `a(0)=0, a(1)=2, a(2)=3` -/
theorem A047386.P16149071443031591611.correct : A047386.P16149071443031591611.Spec := by
  have hF0 : P16149071443031591611.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [0, 2, 3] (fun n f1 => Nat.lor 2 (f1 (n - 3))) (n := 0) (by decide)
    simpa [P16149071443031591611.f1] using h
  have hF1 : P16149071443031591611.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [0, 2, 3] (fun n f1 => Nat.lor 2 (f1 (n - 3))) (n := 1) (by decide)
    simpa [P16149071443031591611.f1] using h
  have hF2 : P16149071443031591611.f1 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [0, 2, 3] (fun n f1 => Nat.lor 2 (f1 (n - 3))) (n := 2) (by decide)
    simpa [P16149071443031591611.f1] using h
  have hB0 : P2577178386288031813.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 7] : List ℤ) (fun n b => b (n - 1) + b (n - 3) - b (n - 4)) (n := 0) (by decide)
    simpa [P2577178386288031813.a] using h
  have hB1 : P2577178386288031813.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 7] : List ℤ) (fun n b => b (n - 1) + b (n - 3) - b (n - 4)) (n := 1) (by decide)
    simpa [P2577178386288031813.a] using h
  have hB2 : P2577178386288031813.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 7] : List ℤ) (fun n b => b (n - 1) + b (n - 3) - b (n - 4)) (n := 2) (by decide)
    simpa [P2577178386288031813.a] using h
  have hB3 : P2577178386288031813.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 7] : List ℤ) (fun n b => b (n - 1) + b (n - 3) - b (n - 4)) (n := 3) (by decide)
    simpa [P2577178386288031813.a] using h
  have hFstep : ∀ n, 3 ≤ n → P16149071443031591611.f1 n = Nat.lor 2 (P16149071443031591611.f1 (n - 3)) := by
    intro n hn
    have hlt : n - 3 < n := by omega
    have h := SequenceMachineLib.rec_of_le [0, 2, 3] (fun n f1 => Nat.lor 2 (f1 (n - 3))) (n := n) (by simpa using hn)
    simpa [P16149071443031591611.f1, hlt] using h
  have hF3 : P16149071443031591611.f1 3 = 2 := by
    have h : P16149071443031591611.f1 3 = Nat.lor 2 0 := by
      rw [hFstep 3 (by omega), show (3 - 3 : ℕ) = 0 by omega, hF0]
    rw [h]; decide
  have hFchar : ∀ n, P16149071443031591611.f1 n = if n = 0 then 0 else if n % 3 = 2 then 3 else 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn4 : n < 4
      · interval_cases n <;> simp [hF0, hF1, hF2, hF3]
      · rw [hFstep n (by omega), ih (n - 3) (by omega)]
        rw [if_neg (show ¬(n - 3 = 0) by omega), if_neg (show ¬(n = 0) by omega), show (n - 3) % 3 = n % 3 by omega]
        split_ifs <;> decide
  have hAdef : ∀ m, P16149071443031591611.a m = ∑ j ∈ Finset.range (m + 1), P16149071443031591611.f1 j := by
    intro m
    simp [P16149071443031591611.a]
  have hsum3 : ∀ k, (∑ j ∈ Finset.range (k + 3), P16149071443031591611.f1 j) = (∑ j ∈ Finset.range k, P16149071443031591611.f1 j) + P16149071443031591611.f1 k + P16149071443031591611.f1 (k + 1) + P16149071443031591611.f1 (k + 2) := by
    intro k
    simp [Finset.sum_range_succ, add_assoc]
  have hAstep3 : ∀ n, 3 ≤ n → P16149071443031591611.a n = P16149071443031591611.a (n - 3) + 7 := by
    intro n hn
    have hsum7 : P16149071443031591611.f1 (n - 2) + P16149071443031591611.f1 (n - 1) + P16149071443031591611.f1 n = 7 := by
      have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
        have hlt := Nat.mod_lt n (show 0 < 3 by norm_num)
        omega
      rcases hm with hm | hm | hm <;> rw [hFchar (n - 2), hFchar (n - 1), hFchar n] <;> split_ifs <;> omega
    rw [hAdef n, hAdef (n - 3), show n + 1 = (n - 2) + 3 by omega, hsum3 (n - 2), show (n - 3) + 1 = n - 2 by omega, show (n - 2) + 1 = n - 1 by omega, show (n - 2) + 2 = n by omega]
    omega
  have hBrec : ∀ n, 4 ≤ n → P2577178386288031813.a n = P2577178386288031813.a (n - 1) + P2577178386288031813.a (n - 3) - P2577178386288031813.a (n - 4) := by
    intro n hn
    have h1 : n - 1 < n := by omega
    have h2 : n - 3 < n := by omega
    have h4 : n - 4 < n := by omega
    have h := SequenceMachineLib.rec_of_le ([0, 2, 5, 7] : List ℤ) (fun n b => b (n - 1) + b (n - 3) - b (n - 4)) (n := n) (by simpa using hn)
    simpa [P2577178386288031813.a, h1, h2, h4] using h
  have hBstep3 : ∀ n, 3 ≤ n → P2577178386288031813.a n = P2577178386288031813.a (n - 3) + 7 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases hn4 : n < 4
      · interval_cases n <;> simp [hB0, hB3]
      · have hn4ge : 4 ≤ n := by omega
        have hprev := ih (n - 1) (by omega) (by omega)
        rw [show (n - 1) - 3 = n - 4 by omega] at hprev
        rw [hBrec n hn4ge, hprev]
        ring
  have hmain : ∀ n, (P16149071443031591611.a n : ℤ) = P2577178386288031813.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn3 : n < 3
      · interval_cases n <;> simp [hAdef, Finset.sum_range_succ, hF0, hF1, hF2, hB0, hB1, hB2]
      · have hn3ge : 3 ≤ n := by omega
        have hAstep : P16149071443031591611.a n = P16149071443031591611.a (n - 3) + 7 := hAstep3 n hn3ge
        have hBstep : P2577178386288031813.a n = P2577178386288031813.a (n - 3) + 7 := hBstep3 n hn3ge
        have hcast : (P16149071443031591611.a n : ℤ) = (P16149071443031591611.a (n - 3) : ℤ) + 7 := by
          rw [hAstep]
          push_cast
          ring
        rw [hcast, ih (n - 3) (by omega), ← hBstep]
  intro n
  simp [A047386, hmain n]
