import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(a(n-3))]` with `a(0)=2, a(1)=2, a(2)=1, a(3)=4` -/
theorem A047378.P16933796006840294227.correct : A047378.P16933796006840294227.Spec := by
  intro n
  show (P16933796006840294227.a n : ℤ) = A047378.P13086821730108616353.a n
  have hf0 : P16933796006840294227.f1 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℕ), 2, 1, 4] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 0) (by decide)
    simpa [P16933796006840294227.f1] using h
  have hf1 : P16933796006840294227.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℕ), 2, 1, 4] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 1) (by decide)
    simpa [P16933796006840294227.f1] using h
  have hf2 : P16933796006840294227.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℕ), 2, 1, 4] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 2) (by decide)
    simpa [P16933796006840294227.f1] using h
  have hf3 : P16933796006840294227.f1 3 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℕ), 2, 1, 4] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := 3) (by decide)
    simpa [P16933796006840294227.f1] using h
  have hFrec : ∀ k, 4 ≤ k → P16933796006840294227.f1 k = SequenceMachineLib.digitalRoot (P16933796006840294227.f1 (k - 3) : ℤ) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(2 : ℕ), 2, 1, 4] (fun n f1 => SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)) (n := k) (by simpa using hk)
    have hlt : k - 3 < k := by omega
    simpa [P16933796006840294227.f1, hlt] using h
  have hFdr : ∀ k, SequenceMachineLib.digitalRoot (P16933796006840294227.f1 k : ℤ) = P16933796006840294227.f1 k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> simp [hf0, hf1, hf2, hf3] <;> norm_num [SequenceMachineLib.digitalRoot]
      · have hk4 : 4 ≤ k := by omega
        have ih' := ih (k - 3) (by omega)
        have hFk : P16933796006840294227.f1 k = P16933796006840294227.f1 (k - 3) := by
          rw [hFrec k hk4]
          exact ih'
        rw [hFk]
        exact ih'
  have hFstep : ∀ k, 4 ≤ k → P16933796006840294227.f1 k = P16933796006840294227.f1 (k - 3) := by
    intro k hk
    rw [hFrec k hk]
    exact hFdr (k - 3)
  have hA_apply : ∀ n, P16933796006840294227.a n = ∑ j ∈ Finset.range (n + 1), P16933796006840294227.f1 j := by
    intro n
    simp [P16933796006840294227.a]
  have hAstep : ∀ n, 1 ≤ n → (P16933796006840294227.a n : ℤ) = (P16933796006840294227.a (n - 1) : ℤ) + (P16933796006840294227.f1 n : ℤ) := by
    intro n hn
    rw [hA_apply n, hA_apply (n - 1)]
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1, Finset.sum_range_succ]
    push_cast
    ring
  have hb0 : A047378.P13086821730108616353.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 4, 5, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047378.P13086821730108616353.a] using h
  have hb1 : A047378.P13086821730108616353.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 4, 5, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047378.P13086821730108616353.a] using h
  have hb2 : A047378.P13086821730108616353.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 4, 5, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047378.P13086821730108616353.a] using h
  have hb3 : A047378.P13086821730108616353.a 3 = 9 := by
    have h := SequenceMachineLib.rec_of_lt [(2 : ℤ), 4, 5, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047378.P13086821730108616353.a] using h
  have hBrec : ∀ k, 4 ≤ k → A047378.P13086821730108616353.a k = A047378.P13086821730108616353.a (k - 1) + A047378.P13086821730108616353.a (k - 3) - A047378.P13086821730108616353.a (k - 4) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(2 : ℤ), 4, 5, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k) (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h3 : k - 3 < k := by omega
    have h4 : k - 4 < k := by omega
    simpa [A047378.P13086821730108616353.a, h1, h3, h4] using h
  have hMain : ∀ n, (P16933796006840294227.a n : ℤ) = A047378.P13086821730108616353.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> norm_num [hA_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hb0, hb1, hb2, hb3]
      · have hn4 : 4 ≤ n := by omega
        have ih1 := ih (n - 1) (by omega)
        have ih3 := ih (n - 3) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have hAn := hAstep n (by omega)
        have hA3 := hAstep (n - 3) (by omega)
        have hsub : n - 3 - 1 = n - 4 := by omega
        rw [hsub] at hA3
        rw [hAn, hFstep n hn4, hBrec n hn4, ← ih1, ← ih3, ← ih4, hA3]
        ring
  exact hMain n
