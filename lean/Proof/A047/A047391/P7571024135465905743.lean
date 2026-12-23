import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[or(2, a(n-3))]` with `a(0)=1, a(1)=2, a(2)=2` -/
theorem A047391.P7571024135465905743.correct : A047391.P7571024135465905743.Spec := by
  have hF0 : P7571024135465905743.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [1, 2, 2] (fun n f1 => Nat.lor 2 (f1 (n - 3))) (n := 0) (by decide)
    simpa [P7571024135465905743.f1] using h
  have hF1 : P7571024135465905743.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [1, 2, 2] (fun n f1 => Nat.lor 2 (f1 (n - 3))) (n := 1) (by decide)
    simpa [P7571024135465905743.f1] using h
  have hF2 : P7571024135465905743.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [1, 2, 2] (fun n f1 => Nat.lor 2 (f1 (n - 3))) (n := 2) (by decide)
    simpa [P7571024135465905743.f1] using h
  have hBdef : ∀ m, P4342711291905320168.a m = (m : ℤ) + ⌊((4 * (m + 1) : ℤ) - 1 : ℚ) / 3⌋ := by
    intro m
    simp [P4342711291905320168.a]
  have hB0 : P4342711291905320168.a 0 = 1 := by
    rw [hBdef]
    norm_num
  have hB1 : P4342711291905320168.a 1 = 3 := by
    rw [hBdef]
    norm_num
  have hB2 : P4342711291905320168.a 2 = 5 := by
    rw [hBdef]
    norm_num
  have hFstep : ∀ n, 3 ≤ n → P7571024135465905743.f1 n = Nat.lor 2 (P7571024135465905743.f1 (n - 3)) := by
    intro n hn
    have hlt : n - 3 < n := by omega
    have h := SequenceMachineLib.rec_of_le [1, 2, 2] (fun n f1 => Nat.lor 2 (f1 (n - 3))) (n := n) (by simpa using hn)
    simpa [P7571024135465905743.f1, hlt] using h
  have hF3 : P7571024135465905743.f1 3 = 3 := by
    have h : P7571024135465905743.f1 3 = Nat.lor 2 1 := by
      rw [hFstep 3 (by omega), show (3 - 3 : ℕ) = 0 by omega, hF0]
    rw [h]; decide
  have hFchar : ∀ n, P7571024135465905743.f1 n = if n = 0 then 1 else if n % 3 = 0 then 3 else 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn4 : n < 4
      · interval_cases n <;> simp [hF0, hF1, hF2, hF3]
      · have hn4ge : 4 ≤ n := by omega
        rw [hFstep n (by omega), ih (n - 3) (by omega)]
        rw [if_neg (show ¬(n - 3 = 0) by omega), if_neg (show ¬(n = 0) by omega), show (n - 3) % 3 = n % 3 by omega]
        split_ifs <;> decide
  have hAdef : ∀ m, P7571024135465905743.a m = ∑ j ∈ Finset.range (m + 1), P7571024135465905743.f1 j := by
    intro m
    simp [P7571024135465905743.a]
  have hBstep3 : ∀ m, P4342711291905320168.a (m + 3) = P4342711291905320168.a m + 7 := by
    intro m
    rw [hBdef (m + 3), hBdef m]
    have heq : (((4 * (((m + 3 : ℕ) : ℤ) + 1) : ℤ) - 1 : ℚ) / 3) = (((4 * ((m : ℤ) + 1) : ℤ) - 1 : ℚ) / 3) + 1 + 1 + 1 + 1 := by
      push_cast
      ring
    rw [heq, Int.floor_add_one, Int.floor_add_one, Int.floor_add_one, Int.floor_add_one]
    push_cast
    ring
  have hsum3 : ∀ k, (∑ j ∈ Finset.range (k + 3), P7571024135465905743.f1 j) = (∑ j ∈ Finset.range k, P7571024135465905743.f1 j) + P7571024135465905743.f1 k + P7571024135465905743.f1 (k + 1) + P7571024135465905743.f1 (k + 2) := by
    intro k
    simp [Finset.sum_range_succ, add_assoc]
  have hmain : ∀ n, (P7571024135465905743.a n : ℤ) = P4342711291905320168.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn3 : n < 3
      · interval_cases n <;> simp [hAdef, Finset.sum_range_succ, hF0, hF1, hF2, hB0, hB1, hB2]
      · have hn3ge : 3 ≤ n := by omega
        have hsum7 : P7571024135465905743.f1 (n - 2) + P7571024135465905743.f1 (n - 1) + P7571024135465905743.f1 n = 7 := by
          have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
            have hlt := Nat.mod_lt n (show 0 < 3 by norm_num)
            omega
          rcases hm with hm | hm | hm <;> rw [hFchar (n - 2), hFchar (n - 1), hFchar n] <;> split_ifs <;> omega
        have hAstep : P7571024135465905743.a n = P7571024135465905743.a (n - 3) + 7 := by
          rw [hAdef n, hAdef (n - 3), show n + 1 = (n - 2) + 3 by omega, hsum3 (n - 2), show (n - 3) + 1 = n - 2 by omega, show (n - 2) + 1 = n - 1 by omega, show (n - 2) + 2 = n by omega]
          omega
        have hBstep : P4342711291905320168.a n = P4342711291905320168.a (n - 3) + 7 := by
          have h := hBstep3 (n - 3)
          rwa [show (n - 3) + 3 = n by omega] at h
        have hcast : (P7571024135465905743.a n : ℤ) = (P7571024135465905743.a (n - 3) : ℤ) + 7 := by
          rw [hAstep]
          push_cast
          ring
        rw [hcast, ih (n - 3) (by omega), ← hBstep]
  intro n
  simp [A047391, hmain n]
