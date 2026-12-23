import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[or(1, a(n-3))]` with `a(0)=2, a(1)=1, a(2)=3` -/
theorem A047284.P4236000799906586372.correct : A047284.P4236000799906586372.Spec := by
  have hF0 : P4236000799906586372.f1 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [2, 1, 3] (fun n f1 => Nat.lor 1 (f1 (n - 3))) (n := 0) (by decide)
    simpa [P4236000799906586372.f1] using h
  have hF1 : P4236000799906586372.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [2, 1, 3] (fun n f1 => Nat.lor 1 (f1 (n - 3))) (n := 1) (by decide)
    simpa [P4236000799906586372.f1] using h
  have hF2 : P4236000799906586372.f1 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [2, 1, 3] (fun n f1 => Nat.lor 1 (f1 (n - 3))) (n := 2) (by decide)
    simpa [P4236000799906586372.f1] using h
  have hFstep : ∀ n, 3 ≤ n → P4236000799906586372.f1 n = Nat.lor 1 (P4236000799906586372.f1 (n - 3)) := by
    intro n hn
    have hlt : n - 3 < n := by omega
    have h := SequenceMachineLib.rec_of_le [2, 1, 3] (fun n f1 => Nat.lor 1 (f1 (n - 3))) (n := n) (by simpa using hn)
    simpa [P4236000799906586372.f1, hlt] using h
  have hF3 : P4236000799906586372.f1 3 = 3 := by
    have h : P4236000799906586372.f1 3 = Nat.lor 1 2 := by
      rw [hFstep 3 (by omega), show (3 - 3 : ℕ) = 0 by omega, hF0]
    rw [h]; decide
  have hFchar : ∀ n, P4236000799906586372.f1 n = if n = 0 then 2 else if n % 3 = 1 then 1 else 3 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn4 : n < 4
      · interval_cases n <;> simp [hF0, hF1, hF2, hF3]
      · have hn4ge : 4 ≤ n := by omega
        rw [hFstep n (by omega), ih (n - 3) (by omega)]
        rw [if_neg (show ¬(n - 3 = 0) by omega), if_neg (show ¬(n = 0) by omega), show (n - 3) % 3 = n % 3 by omega]
        split_ifs <;> decide
  have hB0 : P9390719853575627462.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 3, 6, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [P9390719853575627462.a] using h
  have hB1 : P9390719853575627462.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 3, 6, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [P9390719853575627462.a] using h
  have hB2 : P9390719853575627462.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 3, 6, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [P9390719853575627462.a] using h
  have hB3 : P9390719853575627462.a 3 = 9 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 3, 6, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [P9390719853575627462.a] using h
  have hBstep : ∀ n, 4 ≤ n → P9390719853575627462.a n = P9390719853575627462.a (n - 1) + P9390719853575627462.a (n - 3) - P9390719853575627462.a (n - 4) := by
    intro n hn
    have hlt1 : n - 1 < n := by omega
    have hlt3 : n - 3 < n := by omega
    have hlt4 : n - 4 < n := by omega
    have h := SequenceMachineLib.rec_of_le [(2 : ℤ), 3, 6, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)
    simpa [P9390719853575627462.a, hlt1, hlt3, hlt4] using h
  have hAdef : ∀ m, P4236000799906586372.a m = ∑ j ∈ Finset.range (m + 1), P4236000799906586372.f1 j := by
    intro m
    simp [P4236000799906586372.a]
  have hAstep : ∀ m, 1 ≤ m → P4236000799906586372.a m = P4236000799906586372.a (m - 1) + P4236000799906586372.f1 m := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp [hAdef, Finset.sum_range_succ]
  have hmain : ∀ n, (P4236000799906586372.a n : ℤ) = P9390719853575627462.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn4 : n < 4
      · interval_cases n <;> simp [hAdef, Finset.sum_range_succ, hF0, hF1, hF2, hF3, hB0, hB1, hB2, hB3]
      · have hn4ge : 4 ≤ n := by omega
        have hFeq : P4236000799906586372.f1 n = P4236000799906586372.f1 (n - 3) := by
          rw [hFchar n, hFchar (n - 3), if_neg (show ¬(n = 0) by omega), if_neg (show ¬(n - 3 = 0) by omega), show (n - 3) % 3 = n % 3 by omega]
        have hAn : P4236000799906586372.a n = P4236000799906586372.a (n - 1) + P4236000799906586372.f1 n := hAstep n (by omega)
        have hAn3 : P4236000799906586372.a (n - 3) = P4236000799906586372.a (n - 4) + P4236000799906586372.f1 (n - 3) := by
          have h := hAstep (n - 3) (by omega)
          rwa [show (n - 3) - 1 = n - 4 by omega] at h
        have hB : P9390719853575627462.a n = P9390719853575627462.a (n - 1) + P9390719853575627462.a (n - 3) - P9390719853575627462.a (n - 4) := hBstep n (by omega)
        rw [hB, ← ih (n - 1) (by omega), ← ih (n - 3) (by omega), ← ih (n - 4) (by omega)]
        have hcast : (P4236000799906586372.a n : ℤ) = (P4236000799906586372.a (n - 1) : ℤ) + (P4236000799906586372.f1 n : ℤ) := by
          have h := congrArg (fun x : ℕ => (x : ℤ)) hAn
          simpa using h
        have hcast3 : (P4236000799906586372.a (n - 3) : ℤ) = (P4236000799906586372.a (n - 4) : ℤ) + (P4236000799906586372.f1 (n - 3) : ℤ) := by
          have h := congrArg (fun x : ℕ => (x : ℤ)) hAn3
          simpa using h
        have hFeqZ : (P4236000799906586372.f1 n : ℤ) = (P4236000799906586372.f1 (n - 3) : ℤ) := by
          rw [hFeq]
        rw [hcast, hcast3, hFeqZ]
        ring
  intro n
  simp [A047284, hmain n]
