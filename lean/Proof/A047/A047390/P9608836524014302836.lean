import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[or(2, a(n-3))]` with `a(0)=0, a(1)=3, a(2)=2` -/
theorem A047390.P9608836524014302836.correct : A047390.P9608836524014302836.Spec := by
  have hF0 : P9608836524014302836.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [0, 3, 2] (fun n f1 => Nat.lor 2 (f1 (n - 3))) (n := 0) (by decide)
    simpa [P9608836524014302836.f1] using h
  have hF1 : P9608836524014302836.f1 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [0, 3, 2] (fun n f1 => Nat.lor 2 (f1 (n - 3))) (n := 1) (by decide)
    simpa [P9608836524014302836.f1] using h
  have hF2 : P9608836524014302836.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [0, 3, 2] (fun n f1 => Nat.lor 2 (f1 (n - 3))) (n := 2) (by decide)
    simpa [P9608836524014302836.f1] using h
  have hBdef : ∀ m, P16633236360033250436.a m = (2 * m : ℤ) + ⌈(m : ℚ) / 3⌉ := by
    intro m
    simp [P16633236360033250436.a]
  have hB0 : P16633236360033250436.a 0 = 0 := by
    rw [hBdef]
    norm_num
  have hB1 : P16633236360033250436.a 1 = 3 := by
    rw [hBdef]
    norm_num
  have hB2 : P16633236360033250436.a 2 = 5 := by
    rw [hBdef]
    norm_num
  have hFstep : ∀ n, 3 ≤ n → P9608836524014302836.f1 n = Nat.lor 2 (P9608836524014302836.f1 (n - 3)) := by
    intro n hn
    have hlt : n - 3 < n := by omega
    have h := SequenceMachineLib.rec_of_le [0, 3, 2] (fun n f1 => Nat.lor 2 (f1 (n - 3))) (n := n) (by simpa using hn)
    simpa [P9608836524014302836.f1, hlt] using h
  have hF3 : P9608836524014302836.f1 3 = 2 := by
    have h : P9608836524014302836.f1 3 = Nat.lor 2 0 := by
      rw [hFstep 3 (by omega), show (3 - 3 : ℕ) = 0 by omega, hF0]
    rw [h]; decide
  have hFchar : ∀ n, P9608836524014302836.f1 n = if n = 0 then 0 else if n % 3 = 1 then 3 else 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn4 : n < 4
      · interval_cases n <;> simp [hF0, hF1, hF2, hF3]
      · have hn4ge : 4 ≤ n := by omega
        rw [hFstep n (by omega), ih (n - 3) (by omega)]
        rw [if_neg (show ¬(n - 3 = 0) by omega), if_neg (show ¬(n = 0) by omega), show (n - 3) % 3 = n % 3 by omega]
        split_ifs <;> decide
  have hAdef : ∀ m, P9608836524014302836.a m = ∑ j ∈ Finset.range (m + 1), P9608836524014302836.f1 j := by
    intro m
    simp [P9608836524014302836.a]
  have hBstep3 : ∀ m, P16633236360033250436.a (m + 3) = P16633236360033250436.a m + 7 := by
    intro m
    rw [hBdef (m + 3), hBdef m]
    have heq : (((m + 3 : ℕ) : ℚ)) / 3 = ((m : ℚ)) / 3 + 1 := by
      push_cast
      ring
    rw [heq, Int.ceil_add_one]
    push_cast
    ring
  have hsum3 : ∀ k, (∑ j ∈ Finset.range (k + 3), P9608836524014302836.f1 j) = (∑ j ∈ Finset.range k, P9608836524014302836.f1 j) + P9608836524014302836.f1 k + P9608836524014302836.f1 (k + 1) + P9608836524014302836.f1 (k + 2) := by
    intro k
    simp [Finset.sum_range_succ, add_assoc]
  have hmain : ∀ n, (P9608836524014302836.a n : ℤ) = P16633236360033250436.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn3 : n < 3
      · interval_cases n <;> simp [hAdef, Finset.sum_range_succ, hF0, hF1, hF2, hB0, hB1, hB2]
      · have hn3ge : 3 ≤ n := by omega
        have hsum7 : P9608836524014302836.f1 (n - 2) + P9608836524014302836.f1 (n - 1) + P9608836524014302836.f1 n = 7 := by
          have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
            have hlt := Nat.mod_lt n (show 0 < 3 by norm_num)
            omega
          rcases hm with hm | hm | hm <;> rw [hFchar (n - 2), hFchar (n - 1), hFchar n] <;> split_ifs <;> omega
        have hAstep : P9608836524014302836.a n = P9608836524014302836.a (n - 3) + 7 := by
          rw [hAdef n, hAdef (n - 3), show n + 1 = (n - 2) + 3 by omega, hsum3 (n - 2), show (n - 3) + 1 = n - 2 by omega, show (n - 2) + 1 = n - 1 by omega, show (n - 2) + 2 = n by omega]
          omega
        have hBstep : P16633236360033250436.a n = P16633236360033250436.a (n - 3) + 7 := by
          have h := hBstep3 (n - 3)
          rwa [show (n - 3) + 3 = n by omega] at h
        have hcast : (P9608836524014302836.a n : ℤ) = (P9608836524014302836.a (n - 3) : ℤ) + 7 := by
          rw [hAstep]
          push_cast
          ring
        rw [hcast, ih (n - 3) (by omega), ← hBstep]
  intro n
  simp [A047390, hmain n]
