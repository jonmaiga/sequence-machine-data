import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[or(1, a(n-3))]` with `a(0)=0, a(1)=5, a(2)=1` -/
theorem A047320.P1804108278408272702.correct : A047320.P1804108278408272702.Spec := by
  have hF0 : P1804108278408272702.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [0, 5, 1] (fun n f1 => Nat.lor 1 (f1 (n - 3))) (n := 0) (by decide)
    simpa [P1804108278408272702.f1] using h
  have hF1 : P1804108278408272702.f1 1 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [0, 5, 1] (fun n f1 => Nat.lor 1 (f1 (n - 3))) (n := 1) (by decide)
    simpa [P1804108278408272702.f1] using h
  have hF2 : P1804108278408272702.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [0, 5, 1] (fun n f1 => Nat.lor 1 (f1 (n - 3))) (n := 2) (by decide)
    simpa [P1804108278408272702.f1] using h
  have hB0 : P2280778315708017815.a 0 = 0 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ [0, 5, 6, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 (by decide)
    simpa [P2280778315708017815.a] using h
  have hB1 : P2280778315708017815.a 1 = 5 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ [0, 5, 6, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 (by decide)
    simpa [P2280778315708017815.a] using h
  have hB2 : P2280778315708017815.a 2 = 6 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ [0, 5, 6, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 (by decide)
    simpa [P2280778315708017815.a] using h
  have hB3 : P2280778315708017815.a 3 = 7 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ [0, 5, 6, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 (by decide)
    simpa [P2280778315708017815.a] using h
  have hFstep : ∀ n, 3 ≤ n → P1804108278408272702.f1 n = Nat.lor 1 (P1804108278408272702.f1 (n - 3)) := by
    intro n hn
    have hlt : n - 3 < n := by omega
    have h := SequenceMachineLib.rec_of_le [0, 5, 1] (fun n f1 => Nat.lor 1 (f1 (n - 3))) (n := n) (by simpa using hn)
    simpa [P1804108278408272702.f1, hlt] using h
  have hF3 : P1804108278408272702.f1 3 = 1 := by
    have h : P1804108278408272702.f1 3 = Nat.lor 1 0 := by
      rw [hFstep 3 (by omega), show (3 - 3 : ℕ) = 0 by omega, hF0]
    rw [h]; decide
  have hFchar : ∀ n, P1804108278408272702.f1 n = if n = 0 then 0 else if n % 3 = 1 then 5 else 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn4 : n < 4
      · interval_cases n <;> simp [hF0, hF1, hF2, hF3]
      · have hn4ge : 4 ≤ n := by omega
        rw [hFstep n (by omega), ih (n - 3) (by omega)]
        rw [if_neg (show ¬(n - 3 = 0) by omega), if_neg (show ¬(n = 0) by omega), show (n - 3) % 3 = n % 3 by omega]
        split_ifs <;> decide
  have hBstep : ∀ n, 4 ≤ n → P2280778315708017815.a n = P2280778315708017815.a (n - 1) + P2280778315708017815.a (n - 3) - P2280778315708017815.a (n - 4) := by
    intro n hn
    have h1 : n - 1 < n := by omega
    have h2 : n - 3 < n := by omega
    have h3 : n - 4 < n := by omega
    have h := @SequenceMachineLib.rec_of_le ℤ _ [0, 5, 6, 7] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) n (by simpa using hn)
    simpa [P2280778315708017815.a, h1, h2, h3] using h
  have hBdelta : ∀ m, P2280778315708017815.a (m + 1) = P2280778315708017815.a m + (if m % 3 = 0 then (5 : ℤ) else 1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 3
      · interval_cases m <;> simp [hB0, hB1, hB2, hB3]
      · have hm3 : 3 ≤ m := by omega
        have hstep := hBstep (m + 1) (by omega)
        rw [show (m + 1) - 1 = m by omega, show (m + 1) - 3 = m - 2 by omega, show (m + 1) - 4 = m - 3 by omega] at hstep
        have ih' := ih (m - 3) (by omega)
        rw [show (m - 3) + 1 = m - 2 by omega, show (m - 3) % 3 = m % 3 by omega] at ih'
        rw [hstep, ih']
        ring
  have hBstep3 : ∀ m, P2280778315708017815.a (m + 3) = P2280778315708017815.a m + 7 := by
    intro m
    have hd : (if m % 3 = 0 then (5 : ℤ) else 1) + (if (m + 1) % 3 = 0 then (5 : ℤ) else 1) + (if (m + 2) % 3 = 0 then (5 : ℤ) else 1) = 7 := by
      have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by
        have hlt := Nat.mod_lt m (show 0 < 3 by norm_num)
        omega
      rcases hm with hm | hm | hm
      · rw [if_pos hm, if_neg (show ¬(m + 1) % 3 = 0 by omega), if_neg (show ¬(m + 2) % 3 = 0 by omega)]
        norm_num
      · rw [if_neg (show ¬m % 3 = 0 by omega), if_neg (show ¬(m + 1) % 3 = 0 by omega), if_pos (show (m + 2) % 3 = 0 by omega)]
        norm_num
      · rw [if_neg (show ¬m % 3 = 0 by omega), if_pos (show (m + 1) % 3 = 0 by omega), if_neg (show ¬(m + 2) % 3 = 0 by omega)]
        norm_num
    have h1 := hBdelta m
    have h2 := hBdelta (m + 1)
    have h3 := hBdelta (m + 2)
    rw [show (m + 1) + 1 = m + 2 by omega] at h2
    rw [show (m + 2) + 1 = m + 3 by omega] at h3
    rw [h3, h2, h1]
    linarith [hd]
  have hAdef : ∀ m, P1804108278408272702.a m = ∑ j ∈ Finset.range (m + 1), P1804108278408272702.f1 j := by
    intro m
    simp [P1804108278408272702.a]
  have hsum3 : ∀ k, (∑ j ∈ Finset.range (k + 3), P1804108278408272702.f1 j) = (∑ j ∈ Finset.range k, P1804108278408272702.f1 j) + P1804108278408272702.f1 k + P1804108278408272702.f1 (k + 1) + P1804108278408272702.f1 (k + 2) := by
    intro k
    simp [Finset.sum_range_succ, add_assoc]
  have hmain : ∀ n, (P1804108278408272702.a n : ℤ) = P2280778315708017815.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn3 : n < 3
      · interval_cases n <;> simp [hAdef, Finset.sum_range_succ, hF0, hF1, hF2, hB0, hB1, hB2]
      · have hn3ge : 3 ≤ n := by omega
        have hsum7 : P1804108278408272702.f1 (n - 2) + P1804108278408272702.f1 (n - 1) + P1804108278408272702.f1 n = 7 := by
          have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
            have hlt := Nat.mod_lt n (show 0 < 3 by norm_num)
            omega
          rcases hm with hm | hm | hm <;> rw [hFchar (n - 2), hFchar (n - 1), hFchar n] <;> split_ifs <;> omega
        have hAstep : P1804108278408272702.a n = P1804108278408272702.a (n - 3) + 7 := by
          rw [hAdef n, hAdef (n - 3), show n + 1 = (n - 2) + 3 by omega, hsum3 (n - 2), show (n - 3) + 1 = n - 2 by omega, show (n - 2) + 1 = n - 1 by omega, show (n - 2) + 2 = n by omega]
          omega
        have hBn : P2280778315708017815.a n = P2280778315708017815.a (n - 3) + 7 := by
          have h := hBstep3 (n - 3)
          rwa [show (n - 3) + 3 = n by omega] at h
        have hcast : (P1804108278408272702.a n : ℤ) = (P1804108278408272702.a (n - 3) : ℤ) + 7 := by
          rw [hAstep]
          push_cast
          ring
        rw [hcast, ih (n - 3) (by omega), ← hBn]
  intro n
  simp [A047320, hmain n]
