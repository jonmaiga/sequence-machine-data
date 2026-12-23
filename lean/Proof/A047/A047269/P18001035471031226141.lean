import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[or(1, a(n-4))]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=3` -/
theorem A047269.P18001035471031226141.correct : A047269.P18001035471031226141.Spec := by
  have hF0 : P18001035471031226141.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1, 1, 3] (fun n f1 => Nat.lor 1 (f1 (n - 4))) (n := 0) (by decide)
    simpa [P18001035471031226141.f1] using h
  have hF1 : P18001035471031226141.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1, 1, 3] (fun n f1 => Nat.lor 1 (f1 (n - 4))) (n := 1) (by decide)
    simpa [P18001035471031226141.f1] using h
  have hF2 : P18001035471031226141.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1, 1, 3] (fun n f1 => Nat.lor 1 (f1 (n - 4))) (n := 2) (by decide)
    simpa [P18001035471031226141.f1] using h
  have hF3 : P18001035471031226141.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [0, 1, 1, 3] (fun n f1 => Nat.lor 1 (f1 (n - 4))) (n := 3) (by decide)
    simpa [P18001035471031226141.f1] using h
  have hBdef : ∀ m, P17480727104788875.a m = (m : ℤ) + 2 * ⌊(m + 1 : ℚ) / 4⌋ := by
    intro m
    simp [P17480727104788875.a]
  have hB0 : P17480727104788875.a 0 = 0 := by
    rw [hBdef]
    norm_num
  have hB1 : P17480727104788875.a 1 = 1 := by
    rw [hBdef]
    norm_num
  have hB2 : P17480727104788875.a 2 = 2 := by
    rw [hBdef]
    norm_num
  have hB3 : P17480727104788875.a 3 = 5 := by
    rw [hBdef]
    norm_num
  have hFstep : ∀ n, 4 ≤ n → P18001035471031226141.f1 n = Nat.lor 1 (P18001035471031226141.f1 (n - 4)) := by
    intro n hn
    have hlt : n - 4 < n := by omega
    have h := SequenceMachineLib.rec_of_le [0, 1, 1, 3] (fun n f1 => Nat.lor 1 (f1 (n - 4))) (n := n) (by simpa using hn)
    simpa [P18001035471031226141.f1, hlt] using h
  have hF4 : P18001035471031226141.f1 4 = 1 := by
    have h : P18001035471031226141.f1 4 = Nat.lor 1 0 := by
      rw [hFstep 4 (by omega), show (4 - 4 : ℕ) = 0 by omega, hF0]
    rw [h]
    decide
  have hFchar : ∀ n, P18001035471031226141.f1 n = if n = 0 then 0 else if n % 4 = 3 then 3 else 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn5 : n < 5
      · interval_cases n <;> simp [hF0, hF1, hF2, hF3, hF4]
      · have hn5ge : 5 ≤ n := by omega
        rw [hFstep n (by omega), ih (n - 4) (by omega)]
        rw [if_neg (show ¬(n - 4 = 0) by omega), if_neg (show ¬(n = 0) by omega), show (n - 4) % 4 = n % 4 by omega]
        split_ifs <;> decide
  have hAdef : ∀ m, P18001035471031226141.a m = ∑ j ∈ Finset.range (m + 1), P18001035471031226141.f1 j := by
    intro m
    simp [P18001035471031226141.a]
  have hBstep4 : ∀ m, P17480727104788875.a (m + 4) = P17480727104788875.a m + 6 := by
    intro m
    rw [hBdef (m + 4), hBdef m]
    have heq : ((((m + 4 : ℕ) : ℚ) + 1) / 4) = (((m : ℚ) + 1) / 4) + 1 := by
      push_cast
      ring
    rw [heq, Int.floor_add_one]
    push_cast
    ring
  have hsum4 : ∀ k, (∑ j ∈ Finset.range (k + 4), P18001035471031226141.f1 j) = (∑ j ∈ Finset.range k, P18001035471031226141.f1 j) + P18001035471031226141.f1 k + P18001035471031226141.f1 (k + 1) + P18001035471031226141.f1 (k + 2) + P18001035471031226141.f1 (k + 3) := by
    intro k
    simp [Finset.sum_range_succ, add_assoc]
  have hmain : ∀ n, (P18001035471031226141.a n : ℤ) = P17480727104788875.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn4 : n < 4
      · interval_cases n <;> simp [hAdef, Finset.sum_range_succ, hF0, hF1, hF2, hF3, hB0, hB1, hB2, hB3]
      · have hn4ge : 4 ≤ n := by omega
        have hsum6 : P18001035471031226141.f1 (n - 3) + P18001035471031226141.f1 (n - 2) + P18001035471031226141.f1 (n - 1) + P18001035471031226141.f1 n = 6 := by
          have hm : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
            have hlt := Nat.mod_lt n (show 0 < 4 by norm_num)
            omega
          rcases hm with hm | hm | hm | hm <;> rw [hFchar (n - 3), hFchar (n - 2), hFchar (n - 1), hFchar n] <;> split_ifs <;> omega
        have hAstep : P18001035471031226141.a n = P18001035471031226141.a (n - 4) + 6 := by
          rw [hAdef n, hAdef (n - 4), show n + 1 = (n - 3) + 4 by omega, hsum4 (n - 3), show (n - 3) + 1 = n - 2 by omega, show (n - 3) + 2 = n - 1 by omega, show (n - 3) + 3 = n by omega, show (n - 4) + 1 = n - 3 by omega]
          omega
        have hBstep : P17480727104788875.a n = P17480727104788875.a (n - 4) + 6 := by
          have h := hBstep4 (n - 4)
          rwa [show (n - 4) + 4 = n by omega] at h
        have hcast : (P18001035471031226141.a n : ℤ) = (P18001035471031226141.a (n - 4) : ℤ) + 6 := by
          rw [hAstep]
          push_cast
          ring
        rw [hcast, ih (n - 4) (by omega), ← hBstep]
  intro n
  simp [A047269, hmain n]
